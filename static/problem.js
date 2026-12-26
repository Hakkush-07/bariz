(() => {
  // Linked search results open the discussion. Ordinary visits keep it closed.
  const discussion = document.getElementById('discussion');
  function showLinkedReply() {
    const id = location.hash.slice(1);
    if (!/^(post|solution)-[0-9]+$/.test(id)) return;
    const target = document.getElementById(id);
    if (!target || !discussion?.contains(target)) return;
    discussion.open = true;
    const scroll = () => {
      if (location.hash === '#' + id && discussion.open) target.scrollIntoView();
    };
    scroll();
    if (window.MathJax?.Hub) MathJax.Hub.Queue(scroll);
  }
  showLinkedReply();
  window.addEventListener('load', showLinkedReply, {once:true});
  window.addEventListener('hashchange', showLinkedReply);

  // The archive contains two whitespace conventions for diagram image keys.
  for (const image of document.querySelectorAll('.diagram img')) {
    function fallback() {
      const alternate = image.dataset.fallback;
      if (alternate && image.src !== alternate) {
        delete image.dataset.fallback;
        image.src = alternate;
      } else {
        image.hidden = true;
      }
    }
    image.addEventListener('error', fallback);
    if (image.complete && !image.naturalWidth) fallback();
  }
})();
