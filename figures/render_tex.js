// Typeset the LaTeX snippets used by make_figures.py into tex_cache.json.
// Needs mathjax-full@3: npm install mathjax-full@3.2.2 && node figures/render_tex.js
const fs = require('fs');
const path = require('path');
const {mathjax} = require('mathjax-full/js/mathjax.js');
const {TeX} = require('mathjax-full/js/input/tex.js');
const {SVG} = require('mathjax-full/js/output/svg.js');
const {liteAdaptor} = require('mathjax-full/js/adaptors/liteAdaptor.js');
const {RegisterHTMLHandler} = require('mathjax-full/js/handlers/html.js');
const {AllPackages} = require('mathjax-full/js/input/tex/AllPackages.js');

const snippets = JSON.parse(fs.readFileSync(path.join(__dirname, 'tex_sources.json'), 'utf8'));
const adaptor = liteAdaptor();
RegisterHTMLHandler(adaptor);
const doc = mathjax.document('', {InputJax: new TeX({packages: AllPackages}), OutputJax: new SVG({fontCache: 'none'})});
const out = {};
for (const [key, tex] of Object.entries(snippets)) {
  const node = adaptor.firstChild(doc.convert(tex, {display: true}));
  const inner = adaptor.innerHTML(node);
  if (inner.includes('merror')) throw new Error(`bad TeX for ${key}`);
  out[key] = {tex, viewBox: adaptor.getAttribute(node, 'viewBox').split(' ').map(Number), inner};
}
fs.writeFileSync(path.join(__dirname, 'tex_cache.json'), JSON.stringify(out) + '\n');
console.log(`typeset ${Object.keys(out).length} snippets`);
