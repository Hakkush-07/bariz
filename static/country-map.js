(() => {
  const panel = document.getElementById('country-map');
  const map = document.getElementById('world-map');
  const tip = document.getElementById('map-tip');
  const visit = tip.querySelector('a');
  const countries = new Map();

  // The directory is the source of both the destinations and the displayed totals.
  for (const link of document.querySelectorAll('#directory a[data-country]')) {
    countries.set(link.dataset.country, {
      link, summary: link.querySelector('small').textContent,
      profileOnly: link.dataset.contests === '0', shapes: []
    });
  }

  function country(shape) {
    return countries.get(shape.dataset.name);
  }

  let current;
  function highlight(entry) {
    if (entry === current) return;
    current?.shapes.forEach(shape => shape.classList.remove('active'));
    entry?.shapes.forEach(shape => shape.classList.add('active'));
    current = entry;
  }

  let target;
  function clear() {
    highlight(null);
    target = null;
    tip.hidden = true;
  }

  function inspect(shape, event, touch = false) {
    if (!shape) return clear();
    if (target !== shape) {
      target = shape;
      const entry = country(shape);
      highlight(entry);
      tip.querySelector('strong').textContent = shape.dataset.name;
      tip.querySelector('span').textContent = entry?.summary || 'No archived contests or IMO profile';
      visit.hidden = !entry || !touch;
      if (entry) {
        visit.href = entry.link.href;
        visit.textContent = entry.profileOnly ? 'Open page →' : 'View contests →';
      }
      tip.hidden = false;
    }
    const box = map.getBoundingClientRect();
    const x = event.clientX - box.left, y = event.clientY - box.top;
    const width = tip.offsetWidth, height = tip.offsetHeight, gap = touch ? 24 : 16;
    tip.style.left = clamp(x - width / 2, 8, box.width - width - 8) + 'px';
    tip.style.top = clamp(y > height + gap + 6 ? y - height - gap : y + gap,
                          6, box.height - height - 6) + 'px';
  }

  const clamp = (value, min, max) => Math.max(min, Math.min(max, value));
  const {width, height} = map.viewBox.baseVal;
  const center = {x: width / 2, y: height / 2};
  const zoomIn = document.getElementById('zoom-in');
  const zoomOut = document.getElementById('zoom-out');
  const limit = 16;
  let scale = 1, x = 0, y = 0;

  function enableNavigation(layer) {
    const markers = [...layer.querySelectorAll('circle.available')].map(marker => ({
      marker, cx: marker.cx.baseVal.value, side: Number(marker.dataset.side || 0)
    }));
    function draw() {
      layer.setAttribute('transform', 'translate(' + x + ' ' + y + ') scale(' + scale + ')');
      map.classList.toggle('zoomed', scale > 1);
      zoomIn.disabled = scale >= limit;
      zoomOut.disabled = scale <= 1;
      // Keep islands easy to find at world scale, then reveal the underlying shapes.
      const unit = 1 / (map.getScreenCTM().a * scale);
      for (const {marker, cx, side} of markers) {
        // Separate the two Cyprus markers and the Hong Kong/Macau pair at low zoom.
        const radius = side ? 3 : 3.5;
        marker.style.display = unit < .15 && marker.dataset.name !== 'Macau' ? 'none' : '';
        marker.setAttribute('r', radius * unit);
        marker.setAttribute('cx', cx + side * Math.max(0, 4.5 * unit - .8));
      }
    }

    // Keep the point under the cursor (or between two fingers) fixed while zooming.
    function move(factor, from = center, to = from) {
      clear();
      const next = clamp(scale * factor, 1, limit);
      x = clamp(to.x - (from.x - x) * next / scale, width * (1 - next), 0);
      y = clamp(to.y - (from.y - y) * next / scale, height * (1 - next), 0);
      scale = next;
      draw();
    }

    function point(event) {
      return new DOMPoint(event.clientX, event.clientY).matrixTransform(map.getScreenCTM().inverse());
    }

    zoomIn.onclick = () => move(1.6);
    zoomOut.onclick = () => move(1 / 1.6);
    document.getElementById('zoom-reset').onclick = () => move(0);
    map.addEventListener('wheel', event => {
      // Wheel deltas can be expressed in pixels, lines or pages.
      const unit = event.deltaMode === 1 ? 16 : event.deltaMode === 2 ? height : 1;
      const delta = clamp(event.deltaY * unit, -120, 120);
      if (!delta) return;
      event.preventDefault();
      move(Math.exp(-delta * .004), point(event));
    }, {passive: false});
    map.addEventListener('keydown', event => {
      if (event.ctrlKey || event.metaKey || event.altKey) return;
      const steps = {ArrowLeft: [60, 0], ArrowRight: [-60, 0], ArrowUp: [0, 60], ArrowDown: [0, -60]};
      if (event.key === '+' || event.key === '=') move(1.6);
      else if (event.key === '-') move(1 / 1.6);
      else if (event.key === '0') move(0);
      else if (steps[event.key]) {
        const [dx, dy] = steps[event.key];
        move(1, center, {x: center.x + dx, y: center.y + dy});
      } else return;
      event.preventDefault();
    });

    const pointers = new Map();
    let start, dragged;
    function gesture() {
      const [a, b] = pointers.values();
      if (!b) return a;
      return {x: (a.x + b.x) / 2, y: (a.y + b.y) / 2, distance: Math.hypot(a.x - b.x, a.y - b.y)};
    }
    map.addEventListener('pointerdown', event => {
      if (event.button !== 0) return;
      clear();
      dragged = pointers.size > 0;
      start = event;
      pointers.set(event.pointerId, point(event));
      map.setPointerCapture(event.pointerId);
    });
    map.addEventListener('pointermove', event => {
      if (!pointers.has(event.pointerId)) {
        if (!pointers.size && event.pointerType === 'mouse') {
          inspect(event.target.closest('[data-name]'), event);
        }
        return;
      }
      if (!dragged && Math.hypot(event.clientX - start.clientX, event.clientY - start.clientY) < 5) return;
      dragged = true;
      map.classList.add('moving');
      const before = gesture();
      pointers.set(event.pointerId, point(event));
      const after = gesture();
      move(before.distance > 2 ? after.distance / before.distance : 1, before, after);
    });
    function release(event) {
      if (!pointers.delete(event.pointerId)) return;
      if (pointers.size) return;
      map.classList.remove('moving');
      if (dragged || event.type !== 'pointerup') return;
      const shape = start.target.closest('[data-name]');
      if (event.pointerType !== 'mouse') inspect(shape, event, true);
      else if (shape) country(shape)?.link.click();
    }
    for (const type of ['pointerup', 'pointercancel', 'lostpointercapture']) {
      map.addEventListener(type, release);
    }
    map.addEventListener('pointerleave', event => {
      if (event.pointerType === 'mouse') clear();
    });
    document.addEventListener('pointerdown', event => {
      if (!panel.contains(event.target)) clear();
    });
    document.addEventListener('keydown', event => {
      if (event.key === 'Escape') clear();
    });
    window.addEventListener('resize', () => { clear(); draw(); });
    draw();
  }

  async function load() {
    const response = await fetch(map.dataset.src);
    if (!response.ok) throw new Error(response.statusText);
    const svg = new DOMParser().parseFromString(await response.text(), 'image/svg+xml');
    const layer = document.importNode(svg.querySelector('svg > g'), true);
    for (const shape of layer.querySelectorAll('[data-name]')) {
      const entry = country(shape);
      if (entry) {
        entry.shapes.push(shape);
        shape.classList.add('available');
        if (entry.profileOnly) shape.classList.add('profile-only');
      } else if (shape.localName === 'circle') shape.remove();
    }
    for (const entry of countries.values()) {
      entry.link.addEventListener('focus', () => highlight(entry));
      entry.link.addEventListener('mouseenter', () => highlight(entry));
      entry.link.addEventListener('blur', clear);
      entry.link.addEventListener('mouseleave', clear);
    }
    map.append(layer);
    panel.hidden = false;
    enableNavigation(layer);
  }

  load().catch(error => {
    panel.hidden = true;
    console.warn('The contest map could not load. The country list is still available.', error);
  });
})();
