// Cross-check the fixed d=143 raw outputs with BigInt and no project imports.
'use strict';
const check = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const [long, folder] = process.argv.slice(2);
check(long && folder && process.argv.length === 4, 'supply the long output and six raw streams');
const text = f => fs.readFileSync(f, 'ascii');
const local = name => path.join(__dirname, name + '.csv');
function rows(file) {
    const source = text(file);
    check(source.endsWith('\n'));
    return source.trimEnd().split('\n').slice(1).map(row => row.split(',').map(BigInt));
}

let sum = 0n, factorial = 1n;
for (let i = 1; i <= 143; ++i) {
    factorial *= BigInt(i);
    if ([14, 17, 24, 143].includes(i)) sum += factorial;
}
const D = 959920164403200n, Y = sum / D, H = 1n << 44n, W = H / 16n;
check.equal(Y * D, sum);
function power(x, n) {
    let q = 1n;
    while (n > 0n) {
        if (n % 2n) q = q * x % Y;
        x = x * x % Y;
        n /= 2n;
    }
    return q;
}

const combined = local('min14_six143_factorials');
check.equal(text(local('min14_long143')), text(long));
check(text(long).startsWith(text(local('min14_factorial143'))));
check(text(combined).startsWith(text(long)));
const f = {}, g = {};
const records = rows(combined);
check.equal(records.length, 38);
for (const [k,x,y] of records) {
    check(x > 0n && x < Y && y > 0n && y < Y && x * y % Y === 1n);
    if (k < H) continue;
    check.equal(k % H, 0n);
    check(!f[k/H]);
    f[k/H] = x;
    g[k/H] = y;
}
for (let j = 1; j <= 27; j++) check(f[j]);
check(f[30]);

// Divide consecutive cumulative products to obtain each individual W-block.
const blocks = {1:{}, 5:{}};
const seen = new Set(rows(local('min14_six143')).map(row => row.join()));
check.equal(seen.size, 50);
for (const name of ['x66.1','x64.5','x69.5','x72.1','x72.5','x64.1']) {
    let inverse = 1n;
    for (const row of rows(path.join(folder, name))) {
        const [t,s,n,x,y] = row;
        check.equal('x' + t + '.' + s, name);
        check.equal(x * y % Y, 1n);
        check(seen.delete(row.join()));
        if (n < W) continue;
        const j = t + n / W - 1n;
        check(!blocks[s][j] && j >= 64n && j < 80n);
        check.equal(n % W, 0n);
        blocks[s][j] = x * inverse % Y;
        inverse = y;
    }
}
check.equal(seen.size, 0);

const units = rows(local('min14_six143_units'));
check.equal(units.length, 8);
let u = f[27], c = 1n;
for (let j = 64n; j < 80n; ++j) {
    const e = blocks[1][j] * blocks[5][j] % Y;
    c = c * e % Y;
    if (j < 72n) continue;
    u = u * e % Y;
    const [k,z,v] = units[Number(j - 72n)];
    check.equal(k, (j + 1n) * W * 6n);
    check.equal(z, u);
    check.equal(v * z % Y, 1n);
}
function multiples(d) {
    return power(d, 6n * H / d) * f[30n/d] * g[24n/d] % Y;
}
check.equal(multiples(1n) * multiples(6n) % Y, c * multiples(2n) * multiples(3n) % Y);
console.log('BigInt checked the long output, six streams, eight unit products and 30H identity.');
