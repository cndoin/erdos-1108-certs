"""Instantiate both existing fifth-power tests at d=143 for Y = a^3 b^5."""
from pathlib import Path
from sys import argv

from min14_fourcube143_build import change, source


def build(out):
    core=source('min14_cosets143.cpp','abfe4517b6a8e2a15261189369f8e82a94ba1910c4de793299a8bb1eb5cd7d84')
    masks=source('min14_double143.cpp','5cde3b676254d4da562bdd29294ae3634b80f78a518a93b73175a8adcd55b370')
    run=source('min14_order5.cpp','4e20a554717013826da1fb9cb4ffaab72815b77e8e7292b14c7f16269664cdd9')
    test=source('min14_order5_check.cpp','debdb4dc1a500f3b1e73fbaf611d80e101683363ff4d4bc761b84b1112bd38c1')
    def first(s):
        if s.count('#ifdef FIFTH_CONTINUE')!=2:
            raise ValueError('interval')
        for _ in range(2):
            before,rest=s.split('#ifdef FIFTH_CONTINUE',1)
            active,after=rest.split('#else\n',1)[1].split('#endif\n',1)
            s=before+active+after
        return change(s,'{5,2,100,','{5,3,24,')
    run=change(first(run),'Y = x^2 w^5','Y = x^3 w^5')
    test=change(first(test),'U(x)*x%m*w','U(x)*x%m*x%m*w')
    out.mkdir()
    for name,data in [('min14_cosets143.cpp',core),('min14_double143.cpp',masks),
                      ('batch.cpp',run),('scalar.cpp',test)]:
        (out/name).write_bytes(data.encode('ascii'))


if __name__=='__main__':
    build(Path(argv[1]))
