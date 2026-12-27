// Fixed d=143, integer-only order statistics. No third-party dependencies.
// Invoke with Node from the experiments directory. See min14_threshold143.md.
function audit(patterns, intervals) {
    const check = (ok, what) => { if (!ok) throw new Error(String(what)) }
    const fac = n => n < 2 ? 1n : BigInt(n)*fac(n-1)
    const s = fac(14)+fac(17)+fac(24)+fac(143)
    const d = 959920164403200n
    const y = s/d
    check(y*d === s, 'division')
    const block = 2n**44n, k = 13n*block, unit = 10n**18n, l = 21n*unit
    const body = data => data.trim().split(/\r?\n/).slice(1).map(r => r.split(','))
    const scans = body(intervals)
    check(scans.length === 14, 'interval count')
    scans.forEach((row, i) => {
        const [lo, hi, count, step, a, b, hits] = row.map(BigInt)
        check(row.length === 7 && lo === BigInt(i+7)*unit && hi === lo+unit &&
              count === 538876800n && step === 29682952539240n &&
              a > b && b > 0n && hits === 0n, 'interval '+i)
    })
    const rows = body(patterns).filter(r => r[2] === 'open').map(r => r[0].split(' ').map(Number))
    check(rows.length === 106 && new Set(rows.map(String)).size === 106, 'input')
    const sum = xs => xs.reduce((a,b) => a+b,0)
    const pow = (a,e) => a**BigInt(e)
    const root = (x,e) => {
        let a = 0n, b = x+1n
        while (a+1n < b) {
            const v = (a+b)/2n
            if (pow(v,e) <= x) a = v
            else b = v
        }
        check(pow(a,e) <= x && x < pow(a+1n,e), 'root')
        return a
    }
    const family = es => es.some(e => e%2 === 0) && es.some(e => e%2) &&
                         es.every(e => e%2 === 0 || e === 3 || e === 9)
    check(rows.filter(family).length === 50, 'square and cube')
    // Reserve the lone odd prime when present. Its strict bound is l.
    const stats = es => {
        const odds = es.filter(e => e%2)
        const z = odds.length === 1 ? odds[0] : 0
        const active = es.filter(e => !z || e !== z).sort((a,b) => b-a)
        const c = pow(l,z)
        const m = sum(active)
        check(c*pow(k,m) < y, 'not open at 13')
        const upper = active.map((_,j) => {
            const w = sum(active.slice(0,j))
            return root((y-1n)/(c*pow(k,w)),m-w)
        })
        return {es, z, m, upper}
    }
    const all = rows.map(stats)
    const selected = all.filter(r => r.upper[0] <= 27n*block)
    const square = selected.filter(r => family(r.es))
    check(selected.length === 32 && square.length === 17, 'band')
    for (const [t,n,f] of [[13,106,50],[19,106,50],[20,84,43],[21,75,34],[26,75,34],[27,74,33]]) {
        const pass = all.filter(r => pow(l,r.z)*pow(BigInt(t)*block,r.m) < y)
        check(pass.length === n && pass.filter(r => family(r.es)).length === f, t)
    }
    const cutoff = 10n**15n
    const exceptions = selected.filter(r => r.upper.length < 2 || r.upper[1] >= cutoff)
    check(exceptions.length === 1 && String(exceptions[0].es) === '2,3,10', 'exception')
    const result = ['exponents,active_weight,reserved_odd_exponent,prime_upper_bounds_in_ascending_prime_order']
    for (const {es,z,m,upper} of selected) {
        check(upper.every((a,i) => i === 0 || a >= upper[i-1]), 'order')
        check(upper[0] === ({'16/0':344931135449387n,'12/3':357345546264484n,
                              '4/9':474172298933817n})[m+'/'+z], es)
        result.push([es.join(' '),m,z,upper.join(' ')].join(','))
    }
    return result.join('\n')+'\n'
}

if (require.main === module) {
    const read = name => require('node:fs').readFileSync(__dirname+'/'+name,'utf8')
    process.stdout.write(audit(read('min14_factorial143_patterns.csv'),read('min14_ninth143.csv')))
}
module.exports = audit
