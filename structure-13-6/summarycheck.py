"""Check family projections and their arithmetic, keeping graph coverage separate."""
from extras import py,ROOT,EXT
import sys
if __name__=='__main__':
    if not __debug__:raise RuntimeError('keep assertions')
    if '--primary' in sys.argv:
        __import__('os').environ['L3_PRIMARY']='1'
    py('structure/handoff','verify.py',tags=['18 local images'])
    py('audit-fields/trees','checks.py')
    py('audit-fields/trees','projection.py',tags=['PASS 619823927'])
    py('audit-kernels/maxcone','cuts.py')
    py('audit-kernels/maxcone','check.py','summary','cover.log',tags=['TREES C 563149350 L 6615266 S 10931900 LS 125570'])
    for high,total in ((False,1227264),(True,310879719)):
        py('classes','star.py','--fast',*(['--high'] if high else []),'--get','0',str(total-1),tags=[f'C {total} '])
    low=9126038+80977621
    trees=376203084+46298175+4573645+136074446
    short=152904217+133951+(70425-161)
    high=trees-6615266+(408752-388568)
    assert low==90103659 and trees==563149350 and short==153108432 and high==556554268
    assert low+high+short==799766359
    print('independent of sorter coverage:',low+high+short)
    if '--primary' in sys.argv:
        print('PASS primary family tables')
        sys.exit(0)
    py('.','chains/sorted3.py','classes/run/counter'+EXT,'chains/sorted3.graph',tags=['positive 669892702'])
    py('classes','sorted_path.py','../chains/sorted3.graph','run/sH.graph','run/sL.graph','run/sHL.graph',tags=['union four S L 1305460645','all 1458589261'])
    sorted_count=2*334936211+2*5070+10140
    merged=low+trees+sorted_count-6615266-10931900-263470+125570
    assert merged==1305460645
    assert merged+short+20184==1458589261
    print('with sorter graph and intersections:',merged+short+20184)
    print('PASS family tables')
