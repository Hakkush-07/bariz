(() => {
  'use strict';

  const form = document.getElementById('search-form');
  const query = document.getElementById('query');
  const practice = document.getElementById('practice');
  const error = document.getElementById('query-error');
  const singles = [...form.querySelectorAll('[data-single]')];
  const lists = [...form.querySelectorAll('[data-multiple]')];
  const initial = JSON.parse(document.getElementById('search-data').textContent);
  const clean = s => s.trim();
  const phrase = s => '"' + s.replaceAll('"', '""') + '"';
  const quoted = s => /^[\p{L}\p{N}_.><=][\p{L}\p{N}_.><=-]*$/u.test(s) && !['AND','OR'].includes(s) ? s : phrase(s);

  // Queries use literal LaTeX backslashes. Only double quotes need escaping.
  function serialize(fields) {
    const parts = fields.required.map(phrase);
    for (const terms of fields.either) {
      if (terms.length > 1) parts.push('(' + terms.map(quoted).join(' OR ') + ')');
      else if (terms.length) parts.push(phrase(terms[0]));
    }
    for (const term of fields.excluded) parts.push('-' + quoted(term));
    for (const [name, prefix] of Object.entries({
      tags: 'tag', excluded_tags: '-tag', sources: 'source', excluded_sources: '-source'
    })) {
      for (const value of fields[name]) parts.push(prefix + ':' + quoted(value));
    }
    for (const name of ['contest','country','subject','year','problem','replies','regex']) {
      if (fields[name]) parts.push(name + ':' + quoted(fields[name]));
    }
    if (fields.scope !== 'all') parts.push('in:' + fields.scope);
    if (fields.match !== 'discussion') parts.push('match:' + fields.match);
    if (fields.mode !== 'literal') parts.push('mode:' + fields.mode);
    if (fields.practice) parts.push('practice:on');
    return parts.join(' ');
  }

  function addRow(group, values) {
    const either = group.dataset.multiple === 'either';
    const rows = group.querySelector('.s-rows');
    const row = document.createElement('div');
    row.className = 's-row';
    const label = group.firstElementChild.textContent;
    function addField(value) {
      if (row.children.length) {
        const or = document.createElement('span');
        or.textContent = 'or';
        row.append(or);
      }
      const input = document.createElement('input');
      input.placeholder = group.dataset.placeholder;
      input.value = value;
      input.setAttribute('aria-label', label + ' ' + (rows.children.length+1) +
        (either ? ' option ' + (row.querySelectorAll('input').length+1) : ''));
      if (group.dataset.list) input.setAttribute('list', group.dataset.list);
      row.append(input);
    }
    if (either) {
      for (const value of values || ['', '']) addField(value);
    } else addField(values || '');
    const remove = document.createElement('button');
    remove.type = 'button';
    remove.className = 's-remove';
    remove.setAttribute('aria-label', 'Remove ' + label.toLowerCase());
    remove.textContent = '−';
    remove.onclick = () => {
      row.remove();
      if (!rows.children.length) addRow(group);
      rows.querySelector('input').focus();
      editForm(group.dataset.multiple);
    };
    row.append(remove);
    rows.append(row);
    return row;
  }

  for (const group of lists) {
    group.querySelector('.s-add').onclick = () => addRow(group).querySelector('input').focus();
  }

  function readForm() {
    const fields = {practice: practice.checked};
    for (const field of singles) fields[field.dataset.single] = clean(field.value);
    for (const group of lists) {
      const key = group.dataset.multiple;
      const rows = [...group.querySelectorAll('.s-row')].map(row =>
        [...row.querySelectorAll('input')].map(input => clean(input.value)).filter(Boolean)
      );
      fields[key] = key === 'either' ? rows.filter(row => row.length) : rows.flat();
    }
    return fields;
  }

  function updateCount(fields) {
    const count = ['country','problem','subject','replies','regex','either','excluded',
                   'sources','excluded_sources','excluded_tags'].filter(k => fields[k].length).length
      + Number(fields.match !== 'discussion') + Number(fields.mode !== 'literal');
    document.getElementById('extra-count').textContent = count ? '(' + count + ')' : '';
  }

  function fill(fields, skip = new Set()) {
    for (const field of singles) {
      if (!skip.has(field.dataset.single)) field.value = fields[field.dataset.single];
    }
    for (const group of lists) {
      const key = group.dataset.multiple;
      if (skip.has(key)) continue;
      group.querySelector('.s-rows').replaceChildren();
      const rows = fields[key];
      if (rows.length) rows.forEach(value => addRow(group, value));
      else addRow(group);
    }
    if (!skip.has('practice')) practice.checked = fields.practice;
    updateCount(readForm());
  }
  fill(initial);

  // The server owns the grammar. Ignore stale responses and merge any form
  // edits made while the latest typed query is still being parsed.
  let pending = null;
  let timer;
  let invalid = !error.hidden;
  function showError(text) {
    error.textContent = text;
    error.hidden = !text;
    query.setAttribute('aria-invalid', String(Boolean(text)));
  }
  function parseInput() {
    clearTimeout(timer);
    pending?.controller.abort();
    const job = {controller:new AbortController(), edits:new Set(), text:query.value};
    pending = job;
    invalid = false;
    showError('');
    job.run = async () => {
      if (job.running) return;
      job.running = true;
      try {
        const response = await fetch(form.action + '/parse', {
          method:'POST', signal:job.controller.signal, body:new URLSearchParams({q:job.text})
        });
        const fields = await response.json();
        if (pending !== job) return;
        if (!response.ok) {
          invalid = true;
          showError(fields.error || 'Check your query.');
          return;
        }
        fill(fields, job.edits);
        if (job.edits.size) query.value = serialize(readForm());
      } catch (e) {
        if (pending === job && e.name !== 'AbortError') {
          invalid = true;
          showError('Could not update the filters. Submit your query to search.');
        }
      } finally {
        if (pending === job) {
          pending = null;
          if (job.submit && !invalid) form.requestSubmit(job.submit);
        }
      }
    };
    timer = setTimeout(job.run, 160);
  }
  query.addEventListener('input', parseInput);
  query.addEventListener('blur', () => pending?.run());
  form.addEventListener('submit', e => {
    if (pending && pending.edits.size) {
      e.preventDefault();
      pending.submit = e.submitter || form.querySelector('.s-primary');
      pending.run();
    }
  });
  function editForm(key) {
    if (pending) {
      pending.edits.add(key);
      pending.run();
      return;
    }
    if (invalid && query.value) {
      showError('Correct or clear the query before changing its filters.');
      return;
    }
    const fields = readForm();
    updateCount(fields);
    query.value = serialize(fields);
    showError('');
  }
  form.addEventListener('input', e => {
    if (e.target === query) return;
    const key = e.target.dataset.single || e.target.closest('[data-multiple]')?.dataset.multiple || 'practice';
    editForm(key);
  });

  for (const button of document.querySelectorAll('[data-panel]')) {
    const panel = document.getElementById(button.dataset.panel);
    button.onclick = () => {
      panel.hidden = !panel.hidden;
      button.setAttribute('aria-expanded', String(!panel.hidden));
    };
  }

  // Suggestions are fetched once. Limit each native list to the closest names.
  const fields = form.querySelector('#visual-controls');
  const options = fetch(form.action + '/options').then(r => r.json()).catch(() => null);
  function suggest(input) {
    const id = input.getAttribute('list');
    const name = {competitions:'competition', countries:'country', tags:'tag'}[id];
    if (!name) return;
    options.then(data => {
      if (!data || document.activeElement !== input) return;
      const term = clean(input.value).toLowerCase();
      const list = document.getElementById(id);
      const matches = data[name].filter(([s]) => s.toLowerCase().includes(term));
      const items = matches.slice(0, 60).map(([value, n]) => {
        const option = document.createElement('option');
        option.value = value;
        option.label = value + ' · ' + n.toLocaleString('en') + ' problems';
        return option;
      });
      list.replaceChildren(...items);
    });
  }
  fields.addEventListener('focusin', e => suggest(e.target));
  fields.addEventListener('input', e => suggest(e.target));

  const sort = document.getElementById('result-sort');
  sort?.addEventListener('change', () => sort.form.requestSubmit());
  const copy = document.getElementById('copy-search');
  copy?.addEventListener('click', async () => {
    const url = new URL(copy.dataset.url, location.href).href;
    try {
      await navigator.clipboard.writeText(url);
      const label = copy.querySelector('span');
      label.textContent = 'Copied';
      setTimeout(() => { label.textContent = 'Copy link'; }, 1700);
    } catch {
      window.prompt('Copy this search link', url);
    }
  });

  // Retain expanded snippets and the reader's position even after a full
  // back-navigation reload. A shared link always opens with spoilers closed.
  const threads = [...document.querySelectorAll('.s-matches')];
  const statements = [...document.querySelectorAll('.s-statement')];
  const saved = history.state;
  const returning = performance.getEntriesByType('navigation')[0]?.type === 'back_forward';
  const longStatements = new Set();
  function measureStatements() {
    for (const [index, statement] of statements.entries()) {
      const long = statement.scrollHeight > 162;
      const control = document.getElementById('expand-' + index);
      if (control) {
        control.hidden = !long;
        statement.classList.toggle('is-clipped', long && !longStatements.has(index));
        continue;
      }
      if (!long) continue;
      const button = document.createElement('button');
      button.type = 'button';
      button.className = 's-expand';
      button.id = 'expand-' + index;
      statement.id = 'statement-' + index;
      button.setAttribute('aria-controls', statement.id);
      function setOpen(open) {
        if (open) longStatements.add(index);
        else longStatements.delete(index);
        statement.classList.toggle('is-clipped', !open);
        button.setAttribute('aria-expanded', String(open));
        button.textContent = open ? 'Show less' : 'Show full statement';
      }
      setOpen(Boolean(returning && saved?.statements?.includes(index)));
      button.onclick = () => setOpen(!longStatements.has(index));
      statement.after(button);
    }
  }
  measureStatements();
  window.addEventListener('load', () => {
    if (window.MathJax?.Hub) MathJax.Hub.Queue(measureStatements);
    else measureStatements();
  });
  window.addEventListener('resize', measureStatements);
  window.addEventListener('pagehide', () => {
    const expanded = threads.flatMap((d, i) => d.open ? [i] : []);
    history.replaceState({expanded, statements:[...longStatements], top:window.scrollY,
      advanced:!document.getElementById('advanced').hidden}, '');
  });
  if (saved?.expanded && returning) {
    saved.expanded.forEach(i => { if (threads[i]) threads[i].open = true; });
    if (saved.advanced) document.querySelector('[data-panel="advanced"]').click();
    window.addEventListener('load', () => {
      const restore = () => window.scrollTo(0, saved.top);
      if (window.MathJax?.Hub) MathJax.Hub.Queue(restore);
      else restore();
    });
  }
})();
