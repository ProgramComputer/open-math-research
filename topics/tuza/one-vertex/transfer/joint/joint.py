"""Tests of the common-terminal theorem. See joint.md."""
from review import audit

if __name__ == '__main__':
    assert __debug__
    print('case triangles ranks paths families cut minimum-cuts')
    both = ['aT','cT']
    plain = 'abR ahS cdR ckS acT'
    audit('opposite',plain+' apU aqV cmL cnP','RS UV LP','','bT dT','ac',live=both,require_both=True)
    audit('unexposed',plain+' aeW cfW','RS','','bT dT','ac',live=both)
    audit('ordinary',plain+' aeW cfW','RS WT','','','ac',live=both)
    audit('matching',plain,'RS','TJ','cJ aJ','ac',live=[])
    for i,chosen in enumerate((both, ['aT'], ['cT'])):
        audit('relay'+str(i),plain+' aeW cmW agD afQ eyD fyV glQ','RS','WJ DL QN',
              'bT dT aV gQ eJ gL fN','ac',live=chosen,require_relay='aT' in chosen)
