function setView(name) {
  const views = document.querySelectorAll('.view');
  views.forEach((view) => {
    view.classList.toggle('is-active', view.dataset.view === name);
  });
}

function initView() {
  const hash = window.location.hash.replace('#', '');
  if (hash === 'about') {
    setView('about');
  } else {
    setView('home');
  }
}

document.addEventListener('DOMContentLoaded', () => {
  initView();

  document.querySelectorAll('[data-view]')
    .forEach((link) => {
      link.addEventListener('click', (event) => {
        const view = link.dataset.view;
        if (!view) return;
        if (view === 'about') {
          event.preventDefault();
          window.location.hash = 'about';
          setView('about');
        }
      });
    });

  window.addEventListener('hashchange', initView);
});
