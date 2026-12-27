"""Independent arithmetic and regression checks for the d=143 extension."""
import contextlib
import csv
import io
import tempfile
import unittest
from collections import Counter
from math import gcd, isqrt
from pathlib import Path
import min14_factorial143 as c
from min14_live143 import prime


class Tests(unittest.TestCase):
    def test_factorial_rows(self):
        path=c.ROOT/'min14_factorial143.csv'
        self.assertEqual(c.verify_rows(path,c.SMALL+c.LARGE),2**46)
        with path.open() as f:
            rows=list(csv.DictReader(f))
        for row in rows:
            a=int(row['factorial_mod_Y'])
            self.assertEqual(pow(a,-1,c.R),int(row['inverse_mod_Y']))
        self.assertLess((2**22+1)*(c.R-1)**2,2**1600)
        self.assertLess(4*2**22+1,8400000000000)

    def test_damage(self):
        lines=(c.ROOT/'min14_factorial143.csv').read_text().splitlines()
        with tempfile.TemporaryDirectory() as tmp:
            path=Path(tmp)/'bad.csv'
            for bad in (lines[:-1],lines+lines[-1:],
                        lines[:-1]+[lines[-1].rsplit(',',1)[0]+',0'],
                        lines[:1]+['4,1,1']+lines[2:]):
                path.write_text('\n'.join(bad))
                with self.assertRaises(ValueError):
                    c.verify_rows(path,c.SMALL+c.LARGE)

    def test_wide(self):
        # Check both power descriptions by explicit enumeration at each
        # modulus. In particular, test the step before multiplying by offsets.
        with (c.ROOT/'min14_mixed143.csv').open() as f:
            rows=list(csv.DictReader(f))
        self.assertEqual(len(rows),2)
        for row in rows:
            q,e,last=map(int,(row['q'],row['e'],row['limit']))
            self.assertEqual(e,2)
            self.assertEqual(last,{7:24*10**18,3:5*10**18}[q])
            stop={7:197,3:67}[q]
            moduli=[q*q]+[p for p in range(3,1201) if prime(p) and p%q==1]
            count,step=1,2
            for m in moduli:
                self.assertEqual(gcd(c.R,m),1)
                h=q-1 if m==q*q else (m-1)//q
                factor=pow(c.R,pow(e,-1,q),m)
                left={factor*pow(u,q,m)%m for u in range(1,m) if gcd(u,m)==1}
                right={z for z in range(1,m) if pow(z,h*e,m)==pow(c.R,h,m)}
                self.assertEqual(left,right)
                if m<=stop:
                    count*=len(left)
                    step*=m
            self.assertEqual((step,count),(int(row['step']),int(row['classes'])))
            self.assertLess(1200+step*64*1200,2**64)
            words=last//step//64+1
            self.assertLess(words,30000)
            self.assertLess(last,64*words*step)
            self.assertLess(64*words*step,2**128)
            if q==7:
                self.assertGreater(last,2**64)

    def test_local_damage(self):
        paths=[c.ROOT/('min14_'+n+'143.csv') for n in ('upper','mixed')]
        with tempfile.TemporaryDirectory() as tmp:
            bad=Path(tmp)/'bad.csv'
            for j,path in enumerate(paths):
                lines=path.read_text().splitlines()
                args=paths[:]
                args[j]=bad
                for v in (lines[:-1],lines+lines[-1:],lines[:-1]+[lines[-1][:-1]+'1']):
                    bad.write_text('\n'.join(v))
                    with self.assertRaises(ValueError):
                        c.verify_local(*args)

    def test_patterns(self):
        rows=list(c.audit())
        self.assertEqual(len(rows),131)
        self.assertEqual(Counter(label for _,_,label in rows),
                         {2**44:4,2**45:3,3*2**44:10,'square':6,'seventh':1,'cube':1,'open':106})
        kept={es for es,_,label in rows if label=='open'}
        self.assertEqual(Counter(map(len,kept)),{2:12,3:34,4:33,5:18,6:7,7:2})
        self.assertEqual({es for es in kept if len(es)==7},
                         {(2,)*6+(3,),(2,)*5+(3,3)})
        self.assertEqual(max(map(sum,kept)),16)
        self.assertIn((2,3),kept)
        self.assertEqual({es for es,_,label in rows if label=='cube'},{(3,3,8)})
        self.assertEqual({es for es,_,label in rows if label=='seventh'},{(2,7,7)})
        for es,x,label in rows:
            self.assertEqual(x<c.R,label=='open')
            if label in ('cube','seventh','square'):
                self.assertLess(c.minimum(es,c.END),c.R)
                self.assertLess(c.minimum(es,8400000000000,
                                {**c.TESTS,**{key:h for _,key,h in c.ADDITIONS}}),c.R)
            if label=='square':
                self.assertEqual(sum(es),15)
                self.assertEqual([e for e in es if e%2],[5])

    def test_reduced_rule_set(self):
        # A direct route to the final list without the older 8.4 trillion scan.
        bounds={(2,1):7*10**18,(3,1):10**18,(3,2):5*10**18,(5,1):6*10**18,
                (5,3):10**18,(5,4):10**17,(7,2):24*10**18,(7,6):10**18}
        self.assertEqual(len(c.direct_lists(c.END,{})),141)
        final=c.direct_lists(c.END,bounds)
        self.assertEqual(final,{es for es,x,label in c.audit() if label=='open'})
        for key in bounds:
            reduced=bounds.copy()
            del reduced[key]
            self.assertTrue(final < c.direct_lists(c.END,reduced))

    def test_costs(self):
        b=2**46
        self.assertLess(b**16,c.R)
        self.assertGreater(b**17,c.R)
        for x in (b**10*(7*10**18)**5,b**14*(24*10**18)**2,b**6*(5*10**18)**8):
            self.assertGreater(x,c.R)

    def test_seven_prime_endpoints(self):
        for k,t in ((1,13965406687091094337144),(2,23803461733336672464558596488620)):
            d=c.END**(14-2*k)
            self.assertLess(t**3*d,c.R)
            self.assertGreaterEqual((t+1)**3*d,c.R)
        self.assertEqual(isqrt(t),4878879147236245)
        self.assertEqual(t//(c.END+1),338267536411313105)
        self.assertEqual(c.R%8,3)

    def test_table(self):
        out=io.StringIO()
        with contextlib.redirect_stdout(out):
            c.main()
        self.assertEqual(out.getvalue(),(c.ROOT/'min14_factorial143_patterns.csv').read_text())


if __name__=='__main__':
    unittest.main()
