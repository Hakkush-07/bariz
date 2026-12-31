(() => {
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
