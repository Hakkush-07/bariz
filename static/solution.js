(() => {
  const proof = document.getElementById('bariz-solution');
  const tabs = proof.querySelector('[role=tablist]');
  const [written, lean] = tabs.querySelectorAll('button');
  const text = document.getElementById('written-proof');
  const formal = document.getElementById('lean-proof');
  const actions = proof.querySelector('.proof-actions');
  const copy = document.getElementById('copy-proof');
  const label = copy.querySelector('span');
  const code = formal.querySelector('code');
  let loading = false;

  // Long proofs can have thousands of highlighted tokens. Only load them on request.
  async function loadSource() {
    if (loading || !copy.disabled) return;
    loading = true;
    code.textContent = 'Loading proof…';
    try {
      const response = await fetch(code.dataset.url);
      if (!response.ok) throw new Error();
      code.innerHTML = await response.text();
      copy.disabled = false;
    } catch {
      code.textContent = 'Could not load the proof. Reopen this tab to retry or use Download.';
    } finally {
      loading = false;
    }
  }

  function select(tab) {
    for (const item of [written, lean]) {
      item.setAttribute('aria-selected', item === tab);
      item.tabIndex = item === tab ? 0 : -1;
    }
    text.hidden = tab !== written;
    actions.hidden = formal.hidden = tab !== lean;
    if (tab === lean) loadSource();
    else typeset();
  }
  for (const tab of [written, lean]) {
    tab.addEventListener('click', () => select(tab));
    tab.addEventListener('keydown', event => {
      let target;
      if (event.key === 'Home') target = written;
      else if (event.key === 'End') target = lean;
      else if (['ArrowLeft', 'ArrowRight'].includes(event.key)) target = tab === lean ? written : lean;
      else return;
      event.preventDefault();
      select(target);
      target.focus();
    });
  }
  tabs.hidden = false;

  let reset;
  copy.addEventListener('click', async () => {
    clearTimeout(reset);
    try {
      await navigator.clipboard.writeText(code.textContent);
      label.textContent = 'Copied';
    } catch {
      window.getSelection().selectAllChildren(code);
      label.textContent = 'Selected';
    }
    reset = setTimeout(() => { label.textContent = 'Copy'; }, 2500);
  });

  // Let MathJax measure the proof at its actual width when it is first revealed.
  function typeset() {
    if (!proof.open || text.hidden || !text.classList.contains('tex2jax_ignore')) return;
    text.classList.remove('tex2jax_ignore');
    const hub = window.MathJax?.Hub;
    if (hub) hub.Queue(['Typeset', hub, text]);
  }
  proof.addEventListener('toggle', typeset);
  typeset();
})();
