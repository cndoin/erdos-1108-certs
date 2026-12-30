// Independent BigInt reconstruction. Use the C++ replays to establish products.
'use strict';
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const H = 1n << 44n;
let sum = 0n, factorial = 1n;
for (let i=1; i<=143; i++) {
  factorial *= BigInt(i);
  if ([14,17,24,143].includes(i)) sum += factorial;
}
const D = 959920164403200n, Y = sum/D;
assert.equal(Y*D,sum);
function pow(a,n) {
  let x=1n;
  for (;n>0n;n>>=1n,a=a*a%Y) if(n&1n) x=x*a%Y;
  return x;
}
const text = name => fs.readFileSync(path.join(__dirname,name),'ascii');
function numbers(name,n) {
  const lines=text(name).split('\n');
  assert.equal(lines.pop(),'');
  lines.shift();
  return lines.map(line=>{
    const row=line.split(',').map(BigInt);
    assert.equal(row.length,n);
    const v=row.at(-2),u=row.at(-1);
    assert(v>0n && v<Y && u>0n && u<Y && v*u%Y===1n);
    return row;
  });
}
const F = new Map(), front = new Map();
assert(text('min14_wheel143_factorials.csv').startsWith(text('min14_six143_factorials.csv')));
for (const [n,x] of numbers('min14_wheel143_factorials.csv',3)) {
  if(n<H)continue;
  assert(n%H===0n && !F.has(n/H));
  F.set(n/H,x);
}
const tiles = new Map(), previous = new Map();
for(const [m,r,a,k,z,u] of numbers('min14_wheel143.csv',6)) {
  const key=[m,r,a].join('/');
  if(k===65536n) {
    let prod=1n;
    for(let j=k;j>0n;j--)prod=prod*(m*(a*H+j-1n)+r)%Y;
    assert.equal(prod,z);
  }
  const [last,inv]=previous.get(key)||[0n,1n];
  assert(k>last);
  const t=[m,r,a*H+last].join('/');
  assert(!tiles.has(t));
  tiles.set(t,[a*H+k,z*inv%Y]);
  previous.set(key,[k,u]);
}
let v=F.get(30n),at=5n*H;
front.set(30n,v);
for(const [n,x] of numbers('min14_wheel143_units.csv',3)){
  for(const r of [5n,1n]){
    const key=[6n,r,at].join('/');
    const [b,q]=tiles.get(key);
    assert.equal(6n*b,n);
    v=v*q%Y;
    tiles.delete(key);
  }
  assert.equal(v,x);
  at=n/6n;
  if(n%H===0n)front.set(n/H,v);
}
function odd(a,b) {
  let v=1n,t=a*H;
  while(t<b*H) {
    const key=[2n,1n,t].join('/');
    const [end,q]=tiles.get(key);
    v=v*q%Y;
    t=end;
    tiles.delete(key);
  }
  assert.equal(t,b*H);
  return v;
}
let base=30n;
for(const [j,z] of F){
  if(j<=30n)continue;
  if(j===32n || j===64n){
    const a=j===32n?15n:30n,b=j/2n;
    assert.equal(z*F.get(a)%Y,F.get(2n*a)*F.get(b)*pow(2n,(b-a)*H)*odd(a,b)%Y);
    continue;
  }
  assert(j%6n===0n && j>base);
  // Over (base H,j H], multiply by the common multiples on the left.
  const lhs=z*front.get(base)*F.get(base/2n)*F.get(base/3n)*F.get(j/6n);
  const rhs=F.get(base)*front.get(j)*F.get(j/2n)*F.get(j/3n)*F.get(base/6n);
  const delta=(j-base)*H;
  assert.equal(lhs*pow(6n,delta/6n)%Y,rhs*pow(2n,delta/2n)*pow(3n,delta/3n)%Y);
  base=j;
}
assert.equal(tiles.size,0);
assert.equal(base*H,at*6n);
console.log('Checked all tiles, unit frontiers and factorials through',String(base),'H');
