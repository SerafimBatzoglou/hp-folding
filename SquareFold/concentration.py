"""S107 to S109, S113 and S127–133. Additional folds for uniform guarantees."""
import inserts
import marked_inserts
import matched_edges
import open_cycle
import swing
from sparse import ceiling
from strip import score


# Capacities that need extra comparisons for 15/44 after S110 and S99.
TARGETS = {91:32,92:32,94:33,95:33,97:34,98:34,100:35,101:35,
           135:47,138:48,141:49,144:50,147:51,150:52,179:62,182:63}


# S127. New capacities after combining S113, S110 and S99.
LIFT = {79:28,80:28,82:29,83:29,85:30,86:30,88:31,89:31,
        117:41,118:41,120:42,121:42,123:43,124:43,126:44,127:44,
        129:45,130:45,132:46,155:54,156:54,158:55,161:56,164:57,
        167:58,170:59,173:60,176:61,193:67,196:68,199:69,202:70,
        205:71,208:72,231:80,234:81}


# S128. These capacities use the 25/73 comparison.
CENTER_TARGETS = {76:27,77:27,78:27,111:39,112:39,114:40,115:40,
                  149:52,150:52,152:53,153:53,184:64,187:65,190:66,
                  222:77,225:78,228:79,257:89,260:90}


# S129. One more singleton is allowed at a lower target.
SLACK_TARGETS = {73:26,74:26,75:26,108:38,109:38,143:50,144:50,
                 146:51,147:51,178:62,179:62,181:63,182:63,
                 213:74,216:75,219:76,248:86,251:87,254:88,283:98,286:99}


# S130. Price the centers blocked by the selected Y units.
BLOCKED_TARGETS = {70:25,71:25,72:25,102:36,103:36,104:36,105:37,106:37,
                   137:48,138:48,140:49,141:49,169:59,170:59,172:60,173:60,
                   175:61,176:61,204:71,205:71,207:72,208:72,210:73,
                   236:82,239:83,242:84,245:85,271:94,274:95,277:96,280:97,
                   303:105,306:106,309:107,312:108,338:117}


# S131. A 12-pair comparison against Y doubles, with a cycle at U=67.
TWELVE_TARGETS = {67:24,68:24,69:24,99:35,100:35,101:35,
                  131:46,132:46,134:47,135:47,163:57,164:57,166:58,167:58,
                  195:68,196:68,198:69,199:69,201:70,202:70,
                  227:79,228:79,230:80,231:80,233:81,234:81,
                  259:90,260:90,262:91,265:92,268:93,
                  291:101,294:102,297:103,300:104,323:112,326:113,
                  329:114,332:115,335:116,355:123,358:124,361:125,
                  364:126,387:134,390:135}


# S132. Retain the second site of a double when freeing an X center.
RETAIN_TARGETS = {64:23,65:23,66:23,96:34,97:34,98:34,
                  128:45,129:45,130:45,157:55,158:55,160:56,161:56,
                  189:66,190:66,192:67,193:67,221:77,222:77,224:78,225:78,
                  253:88,254:88,256:89,257:89,282:98,283:98,285:99,286:99,
                  288:100,314:109,317:110,320:111,346:120,349:121,352:122,
                  378:131,381:132,384:133,407:141,410:142,413:143,
                  416:144,439:152,442:153}


# S133. Extend the S132 comparison beyond the critical optimum 125.
EXTENDED_TARGETS = {93:33,94:33,95:33,125:44,126:44,127:44,
                    154:54,155:54,156:54,186:65,187:65,215:75,216:75,
                    218:76,219:76,247:86,248:86,250:87,251:87,276:96,
                    277:96,279:97,280:97,308:107,309:107,311:108,312:108,
                    337:117,338:117,340:118,343:119,369:128,372:129,
                    375:130,398:138,401:139,404:140,430:149,433:150,
                    436:151,459:159,462:160,465:161,468:162,491:170,
                    494:171,520:180}


# S134. Unpadded marked cuts for U=61, ordinary requests elsewhere.
RING_TARGETS = {61:22,62:22,63:22,122:43,123:43,124:43,151:53,
                152:53,153:53,183:64,184:64,212:74,213:74,241:84,
                242:84,244:85,245:85,273:95,274:95,302:105,303:105,
                305:106,306:106,331:115,332:115,334:116,335:116,363:126,
                364:126,366:127,392:136,395:137,421:146,424:147,427:148,
                453:157,456:158,482:167,485:168,488:169,511:177,514:178,
                517:179,543:188,546:189,572:198}


# S135. At 90, concentrate opposite doubles in a few gaps.
GAP_TARGETS = {90:32,91:32,92:32,180:63,181:63,182:63,209:73,
               210:73,270:94,271:94,299:104,300:104,328:114,329:114,
               360:125,361:125,389:135,390:135,418:145,447:155,450:156,
               479:166,508:176,537:186,540:187,566:196,569:197,598:207}


# S136. Linear comparisons through U=624.
REACH_TARGETS = {119:42,120:42,121:42,238:83,239:83,267:93,268:93,
                 357:124,358:124,386:134,387:134,415:144,416:144,476:165,
                 505:175,534:185,563:195,595:206,624:216}


# S137. Reapply the incidence comparison at a smaller budget.
BUDGET_TARGETS = {148:52,149:52,150:52,177:62,178:62,179:62,206:72,
                  207:72,208:72,235:82,236:82,264:92,265:92,293:102,
                  294:102,296:103,297:103,322:112,323:112,325:113,
                  326:113,351:122,352:122,354:123,355:123,380:132,
                  383:133,409:142,412:143,438:152,441:153,444:154,
                  467:162}


# S139. Use up to two Y singletons in the gap argument.
MIXED_GAP_TARGETS = {87:31,88:31,89:31}


# S141. Use the linear comparison even with no H ends at m=29.
ENDS_TARGETS = {59:21,60:21}


# S140. Linear comparisons for larger optima.
EXCEPT_TARGETS = {116:41,117:41,118:41,145:51,146:51,147:51,174:61,
                  175:61,176:61,203:71,204:71,205:71,229:80,230:80,
                  231:80,232:81,233:81,234:81,258:90,259:90,260:90,
                  261:91,262:91,287:100,288:100,290:101,291:101,316:110,
                  317:110,319:111,320:111,345:120,346:120,348:121,349:121,
                  374:130,375:130,377:131,378:131,403:140,406:141,429:149,
                  432:150,435:151,458:159,461:160,464:161,487:169,490:170}


def select(word,n):
    """Keep the first n H's on each parity, preserving all positions."""
    left = [n,n]
    selected = list(word)
    for i,c in enumerate(word):
        if c=="H":
            if left[i%2]:
                left[i%2] -= 1
            else:
                selected[i] = "P"
    return "".join(selected)


def improve(word,current):
    m,M = sorted((word[::2].count("H"),word[1::2].count("H")))
    U = 2*m+1+int(M>m)
    # Newer comparisons take precedence at overlapping capacities.
    for table,num,den in ((ENDS_TARGETS,69,200),(EXCEPT_TARGETS,69,200),
                          (MIXED_GAP_TARGETS,69,200),(BUDGET_TARGETS,10,29),
                          (REACH_TARGETS,51,148),(GAP_TARGETS,41,119),
                          (RING_TARGETS,31,90),
                          (EXTENDED_TARGETS,21,61),
                          (RETAIN_TARGETS,43,125),
                          (TWELVE_TARGETS,11,32),(BLOCKED_TARGETS,23,67),
                          (SLACK_TARGETS,12,35),(CENTER_TARGETS,25,73),
                          (LIFT,13,38),(TARGETS,15,44)):
        if U in table:
            want = table[U]
            nested = table is not TARGETS
            break
    else:
        if not (28<=m<78 or m==27 and M>=29):
            return current
        num,den,want,nested = 17,50,(17*U+49)//50,False
    if U==58 and M>=30:
        n,want,nested = min(M,31),21,True
        if score(word,current)>=want:
            return current
    else:
        if den*score(word,current)>=num*ceiling(word):
            return current
        n = 29 if m==27 else m+int(M>m)
    if 26*want<9*U or 100000*(want-1)<34622*U-105332:
        return current  # Already covered by S99.
    if U in (61,67):  # At 59, 71 and 103 use the direct comparison.
        if ceiling(word)<U:
            return current  # S99 also covers this smaller degree bound.
        extra = open_cycle.enhanced(word) if U==61 else open_cycle.candidate(word)
        current = max((current,extra),key=lambda v:score(word,v))
        if score(word,current)>=want:
            return current

    selected = select(word,n)
    for draw in (inserts.candidate,marked_inserts.candidate):
        current = max((current,draw(selected)),key=lambda v:score(word,v))
        if score(word,current)>=want:
            return current
    if nested or U in (56,57,59,60,62,63,65,66,68,74,80,86,91,94,97,100,106):
        extra = swing.improve(selected,current)
        current = max((current,extra),key=lambda v:score(word,v))
        if score(word,current)>=want:
            return current
    extra = matched_edges.candidate(selected,request=(n,want))
    return max((current,extra),key=lambda v:score(word,v))
