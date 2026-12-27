// Independent coverage check by all subsets of the active exponents.
function verify(audit, patterns, scans, table) {
    function check(ok) { if (!ok) throw new Error('threshold check') }
    check(audit(patterns,scans) === table)
    for (const [p,s] of [[patterns.replace(',open',',removed'),scans],
                         [patterns,scans.trim().split('\n').slice(0,-1).join('\n')],
                         [patterns,scans.replace(/,0\s*$/,',1')]]) {
        let caught = false
        try { audit(p,s) } catch { caught = true }
        check(caught)
    }
    let y = 0n, f = 1n
    for (let i=1n;i<=143n;i++) {
        f *= i
        if ([14n,17n,24n,143n].includes(i)) y += f
    }
    y /= 959920164403200n
    const k = 228698418577408n, l = 21000000000000000000n
    const items = table.trim().split('\n').slice(1)
    const counts = [0,0,0,0,0,0,0,0]
    const powers = [], exceptions = []
    for (const row of items) {
        const [list,m,z,values] = row.split(',')
        const exps = list.split(' ').map(Number)
        const odd = exps.filter(x => x%2)
        const reserved = odd.length === 1 ? odd[0] : 0
        const active = exps.filter(x => x !== reserved)
        const bounds = values.split(' ').map(BigInt)
        check(+z === reserved && +m === active.reduce((a,b) => a+b,0))
        check(bounds.length === active.length)
        const high = active.filter(e => e >= 3)
        const low = active.filter(e => e === 2)
        const largePower = high.reduce((a,b) => a+b,0)
        const scale = l**BigInt(reserved)*k**BigInt(2*low.length)
        if (!high.length) exceptions.push(list)
        else {
            const limit = 872446486552557n
            check(scale*(limit+1n)**BigInt(largePower) >= y)
            const inFamily = exps.every(e => e%2 === 0 || e === 3 || e === 9)
            powers.push({inFamily,tight: scale*limit**BigInt(largePower) < y})
        }
        // Exhaust the possible assignments to primes below 10^15.
        for (let mask=0;mask<(1<<active.length);mask++) {
            let small = 0, large = 0
            active.forEach((e,i) => {
                if (mask & (1<<i)) small += e
                else large += e
            })
            const prod = l**BigInt(reserved)*k**BigInt(small)*(10n**15n)**BigInt(large)
            if (prod < y) check(large <= ({16:4,12:2,4:0})[m])
        }
        const max = new Array(active.length).fill(false)
        for (let mask=0;mask<(1<<active.length)-1;mask++) {
            let j=0, product=l**BigInt(reserved), degree=0
            active.forEach((e,i) => {
                if (mask & (1<<i)) { product *= k**BigInt(e); j++ }
                else degree += e
            })
            const b = bounds[j]
            check(product*(b+1n)**BigInt(degree) >= y)
            if (product*b**BigInt(degree) < y) max[j] = true
        }
        check(max.every(Boolean))
        bounds.forEach((b,i) => { if (b<1000000000000000n) counts[i]++ })
    }
    check(powers.length === 30 && powers.filter(x => x.inFamily).length === 15)
    check(powers.some(x => x.tight))
    check(exceptions.sort().join('|') === '2 2 2 2 2 2 3|2 2 9')
    check(counts.join() === '32,31,21,8,2,0,0,0')
}

if (require.main === module) {
    const read = name => require('node:fs').readFileSync(__dirname+'/'+name,'utf8')
    verify(require('./min14_threshold143.cjs'),read('min14_factorial143_patterns.csv'),
           read('min14_ninth143.csv'),read('min14_threshold143.csv'))
    console.log('Threshold and subset checks passed')
}
module.exports = verify
