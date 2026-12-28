/* offline: the game is stored on install, each district the first time it is played. A new version replaces the old cache. */
const V = 'coldblock-trial-20261228-135655', CORE = ["./", "index.html", "game.js", "Silkscreen-Regular.ttf", "manifest.webmanifest", "icons/icon-192.png", "icons/icon-512.png", "boards/index.json", "audio/theme_thursday.mp3", "art/family-conn.png", "art/family-op.png", "art/family-upg.png", "art/icons.png", "art/wear-shape.png", "art/wear.png", "boards/title/basingstoke.json", "boards/title/basingstoke.png", "boards/title/rotterdam.json", "boards/title/rotterdam.png", "boards/title/winnipeg.json", "boards/title/winnipeg.png"];
self.addEventListener('install', e => { self.skipWaiting(); e.waitUntil(caches.open(V).then(c => c.addAll(CORE.map(u => new Request(u, {cache: 'reload'}))))); });
self.addEventListener('activate', e => e.waitUntil(caches.keys().then(ks => Promise.all(ks.filter(k => k !== V && k.startsWith('coldblock-trial-')).map(k => caches.delete(k)))).then(() => self.clients.claim())));
self.addEventListener('fetch', e => { const r = e.request; if (r.method !== 'GET' || new URL(r.url).origin !== location.origin) return;
  const nav = r.mode === 'navigate';
  e.respondWith(caches.open(V).then(c => c.match(r, {ignoreSearch: nav}).then(hit => hit || (nav ? fetch(r) : fetch(r, {cache: 'no-cache'})).then(res => { if (res.ok) c.put(r, res.clone()); return res; }).catch(() => nav ? c.match('index.html') : Response.error()))));
});
