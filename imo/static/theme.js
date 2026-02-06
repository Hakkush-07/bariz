(function () {
  function setTheme(theme) {
    var body = document.body;
    var classes = body.className.split(/\s+/).filter(function (c) { return c && c.indexOf('theme-') !== 0; });
    classes.push('theme-' + theme);
    body.className = classes.join(' ');
    localStorage.setItem('theme', theme);
    document.querySelectorAll('.theme-swatch').forEach(function (btn) {
      btn.classList.toggle('is-active', btn.dataset.theme === theme);
    });
  }

  document.addEventListener('DOMContentLoaded', function () {
    var defaultTheme = document.body.dataset.themeDefault || 'yellow';
    var saved = localStorage.getItem('theme') || defaultTheme;
    setTheme(saved);

    document.querySelectorAll('.theme-swatch').forEach(function (btn) {
      btn.addEventListener('click', function () {
        if (btn.dataset.theme) {
          setTheme(btn.dataset.theme);
        }
      });
    });
  });
})();
