module

public import HP3D.StripBurstBook
public import HP3D.StripBurstRecord

/-! A prefix of the ordinary-row BURST proof in postorder. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip.Detour.Library.Burst.Sample

set_option maxRecDepth 32000
set_option maxHeartbeats 6500000

def leaf250 : Record := ⟨true,true,true,true,[],0,[⟨0,true,0,3644⟩,⟨0,true,0,-17060⟩]⟩
def leaf240 : Record := ⟨true,true,true,false,[],0,[⟨0,true,0,3686⟩,⟨0,true,0,-17060⟩]⟩
def leaf236 : Record := ⟨true,true,false,true,[],0,[⟨0,true,0,2901⟩,⟨0,true,1,3813⟩,⟨0,true,0,-17060⟩]⟩
def leaf231 : Record := ⟨true,true,false,false,[],0,[⟨0,true,1,3768⟩,⟨0,true,3,4785⟩,⟨0,true,0,2600⟩,⟨0,true,0,-17060⟩]⟩
def leaf223 : Record := ⟨true,false,true,true,[],0,[⟨0,true,0,3451⟩,⟨0,true,1,3984⟩,⟨0,true,0,-17060⟩]⟩
def leaf214 : Record := ⟨true,false,true,false,[],0,[⟨0,true,15,5562⟩,⟨0,true,56,5704⟩,⟨0,true,17,6254⟩,⟨0,true,58,6185⟩,⟨0,true,52,5620⟩,⟨0,true,64,7718⟩,⟨0,true,62,6747⟩,⟨0,true,31,6821⟩,⟨0,true,79,7680⟩,⟨0,true,81,8163⟩,⟨0,true,66,8191⟩,⟨0,true,1,4150⟩,⟨0,true,77,7350⟩,⟨0,true,101,10121⟩,⟨0,true,47,4750⟩,⟨0,true,83,9856⟩,⟨0,true,93,7159⟩,⟨0,true,97,7796⟩,⟨0,true,0,3386⟩,⟨0,true,46,4000⟩,⟨0,true,39,7125⟩,⟨0,true,107,8457⟩,⟨0,true,105,2631⟩,⟨0,true,5,4515⟩,⟨0,true,109,8116⟩,⟨0,true,112,8980⟩,⟨0,true,111,9000⟩,⟨0,true,0,-17060⟩]⟩
def leaf207 : Record := ⟨true,false,false,true,[],0,[⟨0,true,64,7451⟩,⟨0,true,79,7981⟩,⟨0,true,81,8773⟩,⟨0,true,82,9244⟩,⟨0,true,63,6894⟩,⟨0,true,61,6042⟩,⟨0,true,7,5297⟩,⟨0,true,31,6852⟩,⟨0,true,3,4664⟩,⟨0,true,33,5264⟩,⟨0,true,1,3666⟩,⟨0,true,51,5072⟩,⟨0,true,56,5234⟩,⟨0,true,58,6100⟩,⟨0,true,25,5561⟩,⟨0,true,29,5403⟩,⟨0,true,98,9164⟩,⟨0,true,83,9126⟩,⟨0,true,60,7213⟩,⟨0,true,43,7805⟩,⟨0,true,67,8272⟩,⟨0,true,109,7909⟩,⟨0,true,112,9700⟩,⟨0,true,111,9093⟩,⟨0,true,19,4829⟩,⟨0,true,0,-17060⟩]⟩
def leaf199 : Record := ⟨true,false,false,false,[],0,[⟨0,true,0,-1825⟩,⟨0,true,3,4459⟩,⟨0,true,15,5233⟩,⟨0,true,51,4950⟩,⟨0,true,61,5946⟩,⟨0,true,29,5855⟩,⟨0,true,25,5775⟩,⟨0,true,31,6899⟩,⟨0,true,63,6724⟩,⟨0,true,62,6595⟩,⟨0,true,64,7593⟩,⟨0,true,35,7504⟩,⟨0,true,66,8398⟩,⟨0,true,81,9199⟩,⟨0,true,82,9338⟩,⟨0,true,98,9057⟩,⟨0,true,99,9354⟩,⟨0,true,83,9751⟩,⟨0,true,103,10923⟩,⟨0,true,79,7981⟩,⟨0,true,67,8463⟩,⟨0,true,112,9348⟩,⟨0,true,33,5855⟩,⟨0,true,56,4845⟩,⟨0,true,7,4627⟩,⟨0,true,60,7213⟩,⟨0,true,95,9067⟩,⟨0,true,0,-17060⟩]⟩
def leaf181 : Record := ⟨false,true,true,false,[],0,[⟨0,true,0,3426⟩,⟨0,true,46,3743⟩,⟨0,true,47,4585⟩,⟨0,true,0,-18400⟩]⟩
def leaf174 : Record := ⟨false,true,false,true,[],0,[⟨0,true,16,6484⟩,⟨0,true,26,6976⟩,⟨0,true,28,7343⟩,⟨0,true,79,8185⟩,⟨0,true,36,7883⟩,⟨0,true,35,7513⟩,⟨0,true,4,4725⟩,⟨0,true,47,4925⟩,⟨0,true,1,4324⟩,⟨0,true,58,6179⟩,⟨0,true,0,3491⟩,⟨0,true,2,4247⟩,⟨0,true,40,7780⟩,⟨0,true,67,8272⟩,⟨0,true,43,7905⟩,⟨0,true,42,8872⟩,⟨0,true,41,7730⟩,⟨0,true,73,7792⟩,⟨0,true,44,5895⟩,⟨0,true,48,5125⟩,⟨0,true,49,5119⟩,⟨0,true,110,8289⟩,⟨0,true,109,7880⟩,⟨0,true,112,8951⟩,⟨0,true,111,9125⟩,⟨0,true,107,8248⟩,⟨0,true,0,-18400⟩]⟩
def leaf167 : Record := ⟨false,true,false,false,[],0,[⟨0,true,3,4722⟩,⟨0,true,16,6204⟩,⟨0,true,61,6259⟩,⟨0,true,34,7912⟩,⟨0,true,66,8715⟩,⟨0,true,36,8431⟩,⟨0,true,26,7018⟩,⟨0,true,31,7064⟩,⟨0,true,64,7798⟩,⟨0,true,6,5466⟩,⟨0,true,15,5489⟩,⟨0,true,28,7468⟩,⟨0,true,81,8894⟩,⟨0,true,82,9244⟩,⟨0,true,78,7639⟩,⟨0,true,63,6876⟩,⟨0,true,74,7370⟩,⟨0,true,79,8185⟩,⟨0,true,18,6762⟩,⟨0,true,32,7815⟩,⟨0,true,44,8972⟩,⟨0,true,40,7905⟩,⟨0,true,45,9214⟩,⟨0,true,22,6821⟩,⟨0,true,8,6075⟩,⟨0,true,30,6751⟩,⟨0,true,51,5116⟩,⟨0,true,56,4112⟩,⟨0,true,20,5894⟩,⟨0,true,0,-18400⟩]⟩
def leaf166 : Record := ⟨false,true,false,false,[],0,[⟨0,true,0,2122⟩,⟨0,true,3,4898⟩,⟨0,true,6,5467⟩,⟨0,true,56,5496⟩,⟨0,true,61,6275⟩,⟨0,true,16,6097⟩,⟨0,true,63,6900⟩,⟨0,true,26,6700⟩,⟨0,true,18,6828⟩,⟨0,true,76,6699⟩,⟨0,true,64,7490⟩,⟨0,true,28,7469⟩,⟨0,true,78,7639⟩,⟨0,true,32,7398⟩,⟨0,true,65,6797⟩,⟨0,true,79,8270⟩,⟨0,true,36,8096⟩,⟨0,true,72,8120⟩,⟨0,true,81,8898⟩,⟨0,true,74,8714⟩,⟨0,true,89,9292⟩,⟨0,true,82,9297⟩,⟨0,true,90,9824⟩,⟨0,true,83,9539⟩,⟨0,true,91,8781⟩,⟨0,true,103,9744⟩,⟨0,true,92,10191⟩,⟨0,true,100,9026⟩,⟨0,true,102,8829⟩,⟨0,true,104,4855⟩,⟨0,true,66,7856⟩,⟨0,true,67,8272⟩,⟨0,true,71,7301⟩,⟨0,true,73,8272⟩,⟨0,true,70,7078⟩,⟨0,true,86,7730⟩,⟨0,true,87,8212⟩,⟨0,true,42,8476⟩,⟨0,true,44,8447⟩,⟨0,true,15,4577⟩,⟨0,true,8,6048⟩,⟨0,true,88,8534⟩,⟨0,true,68,6465⟩,⟨0,true,51,5116⟩,⟨0,true,45,8839⟩,⟨0,true,0,-18400⟩]⟩
def leaf159 : Record := ⟨false,false,true,true,[],0,[⟨0,true,1,3933⟩,⟨0,true,3,4785⟩,⟨0,true,11,5342⟩,⟨0,true,0,-18400⟩]⟩
def leaf151 : Record := ⟨false,false,true,false,[],0,[⟨0,true,3,4873⟩,⟨0,true,15,5608⟩,⟨0,true,6,5440⟩,⟨0,true,17,6199⟩,⟨0,true,61,6259⟩,⟨0,true,16,6204⟩,⟨0,true,63,7056⟩,⟨0,true,26,7068⟩,⟨0,true,31,6964⟩,⟨0,true,64,7842⟩,⟨0,true,32,6862⟩,⟨0,true,79,8284⟩,⟨0,true,36,8654⟩,⟨0,true,81,9282⟩,⟨0,true,82,9521⟩,⟨0,true,89,9258⟩,⟨0,true,90,9901⟩,⟨0,true,83,9437⟩,⟨0,true,101,10125⟩,⟨0,true,92,10099⟩,⟨0,true,34,7582⟩,⟨0,true,66,8185⟩,⟨0,true,94,8572⟩,⟨0,true,28,7343⟩,⟨0,true,35,7706⟩,⟨0,true,78,6796⟩,⟨0,true,25,6176⟩,⟨0,true,29,5811⟩,⟨0,true,41,7805⟩,⟨0,true,67,8093⟩,⟨0,true,0,-18400⟩]⟩
def leaf135 : Record := ⟨false,false,false,false,[],0,[⟨0,true,3,4365⟩,⟨0,true,6,5165⟩,⟨0,true,15,4767⟩,⟨0,true,61,5927⟩,⟨0,true,16,5975⟩,⟨0,true,12,5959⟩,⟨0,true,29,5920⟩,⟨0,true,26,6975⟩,⟨0,true,63,6627⟩,⟨0,true,31,6825⟩,⟨0,true,64,7775⟩,⟨0,true,34,7773⟩,⟨0,true,32,7617⟩,⟨0,true,66,8573⟩,⟨0,true,36,8623⟩,⟨0,true,79,8333⟩,⟨0,true,81,9425⟩,⟨0,true,74,9062⟩,⟨0,true,89,9671⟩,⟨0,true,82,9723⟩,⟨0,true,90,10125⟩,⟨0,true,99,10062⟩,⟨0,true,100,9839⟩,⟨0,true,83,9937⟩,⟨0,true,103,11050⟩,⟨0,true,104,9590⟩,⟨0,true,102,10525⟩,⟨0,true,92,10460⟩,⟨0,true,137,11032⟩,⟨0,true,138,10849⟩,⟨0,true,172,10541⟩,⟨0,true,139,7704⟩,⟨0,true,140,8213⟩,⟨0,true,154,11024⟩,⟨0,true,120,10497⟩,⟨0,true,147,11234⟩,⟨0,true,157,10449⟩,⟨0,true,149,11412⟩,⟨0,true,122,11112⟩,⟨0,true,98,9437⟩,⟨0,true,67,8919⟩,⟨0,true,116,9391⟩,⟨0,true,96,8382⟩,⟨0,true,41,7688⟩,⟨0,true,0,-18400⟩]⟩
def leaf123 : Record := ⟨true,true,true,true,[],0,[⟨0,false,0,3592⟩,⟨0,false,0,-17060⟩]⟩
def leaf112 : Record := ⟨true,true,true,false,[],0,[⟨0,false,0,3661⟩,⟨0,false,0,-17060⟩]⟩
def leaf103 : Record := ⟨true,true,false,false,[],0,[⟨0,false,3,4540⟩,⟨0,false,51,5127⟩,⟨0,false,1,3086⟩,⟨0,false,61,4912⟩,⟨0,false,46,3343⟩,⟨0,false,0,-17060⟩]⟩
def leaf91 : Record := ⟨true,false,true,true,[],0,[⟨0,false,0,3426⟩,⟨0,false,2,3843⟩,⟨0,false,1,3956⟩,⟨0,false,0,-17060⟩]⟩
def leaf86 : Record := ⟨true,false,true,false,[],0,[⟨0,false,2,4125⟩,⟨0,false,15,5516⟩,⟨0,false,17,6301⟩,⟨0,false,62,7026⟩,⟨0,false,64,7410⟩,⟨0,false,65,8060⟩,⟨0,false,66,7934⟩,⟨0,false,67,8498⟩,⟨0,false,82,9094⟩,⟨0,false,83,9292⟩,⟨0,false,35,7187⟩,⟨0,false,56,5423⟩,⟨0,false,52,6119⟩,⟨0,false,47,4725⟩,⟨0,false,0,3321⟩,⟨0,false,5,4625⟩,⟨0,false,93,7924⟩,⟨0,false,97,8713⟩,⟨0,false,101,9703⟩,⟨0,false,1,4099⟩,⟨0,false,46,2830⟩,⟨0,false,39,7213⟩,⟨0,false,109,8104⟩,⟨0,false,111,8914⟩,⟨0,false,112,8919⟩,⟨0,false,0,-17060⟩]⟩
def leaf62 : Record := ⟨false,true,true,true,[],0,[⟨0,false,0,3616⟩,⟨0,false,2,4215⟩,⟨0,false,0,-18400⟩]⟩
def leaf55 : Record := ⟨false,true,true,false,[],0,[⟨0,false,46,3793⟩,⟨0,false,47,4160⟩,⟨0,false,6,5502⟩,⟨0,false,2,2819⟩,⟨0,false,0,2477⟩,⟨0,false,0,-18400⟩]⟩
def leaf51 : Record := ⟨false,true,true,false,[],0,[⟨0,false,46,3793⟩,⟨0,false,47,4160⟩,⟨0,false,6,5502⟩,⟨0,false,2,2819⟩,⟨0,false,0,3251⟩,⟨0,false,0,-18400⟩]⟩
def leaf47 : Record := ⟨false,true,false,true,[],0,[⟨0,false,26,7451⟩,⟨0,false,64,7341⟩,⟨0,false,71,8060⟩,⟨0,false,72,8952⟩,⟨0,false,12,6508⟩,⟨0,false,31,6569⟩,⟨0,false,69,7415⟩,⟨0,false,18,6320⟩,⟨0,false,48,5425⟩,⟨0,false,25,6610⟩,⟨0,false,2,4225⟩,⟨0,false,4,4894⟩,⟨0,false,58,6079⟩,⟨0,false,94,8866⟩,⟨0,false,97,8886⟩,⟨0,false,16,6395⟩,⟨0,false,57,6004⟩,⟨0,false,0,3321⟩,⟨0,false,47,4825⟩,⟨0,false,41,8505⟩,⟨0,false,43,7550⟩,⟨0,false,109,9421⟩,⟨0,false,111,10193⟩,⟨0,false,112,9710⟩,⟨0,false,1,4124⟩,⟨0,false,0,-18400⟩]⟩
def leaf38 : Record := ⟨false,true,false,false,[],0,[⟨0,false,2,3767⟩,⟨0,false,3,4922⟩,⟨0,false,47,4339⟩,⟨0,false,15,5063⟩,⟨0,false,56,5349⟩,⟨0,false,6,5498⟩,⟨0,false,51,5509⟩,⟨0,false,61,6332⟩,⟨0,false,16,6137⟩,⟨0,false,62,6948⟩,⟨0,false,68,6900⟩,⟨0,false,18,6830⟩,⟨0,false,31,6716⟩,⟨0,false,64,7518⟩,⟨0,false,32,7550⟩,⟨0,false,69,7682⟩,⟨0,false,71,8348⟩,⟨0,false,36,8083⟩,⟨0,false,72,8947⟩,⟨0,false,44,8546⟩,⟨0,false,74,9348⟩,⟨0,false,88,9294⟩,⟨0,false,90,9763⟩,⟨0,false,100,9527⟩,⟨0,false,104,9869⟩,⟨0,false,103,8746⟩,⟨0,false,92,9855⟩,⟨0,false,91,10137⟩,⟨0,false,102,9378⟩,⟨0,false,45,8129⟩,⟨0,false,75,9656⟩,⟨0,false,41,7195⟩,⟨0,false,37,6253⟩,⟨0,false,28,7393⟩,⟨0,false,26,6735⟩,⟨0,false,8,6095⟩,⟨0,false,112,7999⟩,⟨0,false,111,8379⟩,⟨0,false,0,-18400⟩]⟩
def leaf27 : Record := ⟨false,false,true,true,[],0,[⟨0,false,2,3818⟩,⟨0,false,3,4672⟩,⟨0,false,51,5127⟩,⟨0,false,0,2650⟩,⟨0,false,11,5358⟩,⟨0,false,0,-18400⟩]⟩
def leaf23 : Record := ⟨false,false,true,false,[],0,[⟨0,false,3,4841⟩,⟨0,false,47,4339⟩,⟨0,false,15,5615⟩,⟨0,false,51,5442⟩,⟨0,false,61,6209⟩,⟨0,false,16,6149⟩,⟨0,false,17,6179⟩,⟨0,false,62,7026⟩,⟨0,false,31,6996⟩,⟨0,false,64,7664⟩,⟨0,false,69,7416⟩,⟨0,false,28,7253⟩,⟨0,false,65,8596⟩,⟨0,false,36,8421⟩,⟨0,false,72,9222⟩,⟨0,false,74,9412⟩,⟨0,false,88,9215⟩,⟨0,false,90,9801⟩,⟨0,false,101,9302⟩,⟨0,false,91,10194⟩,⟨0,false,71,8060⟩,⟨0,false,35,7545⟩,⟨0,false,34,7785⟩,⟨0,false,45,8129⟩,⟨0,false,26,6820⟩,⟨0,false,7,4601⟩,⟨0,false,52,6159⟩,⟨0,false,41,8046⟩,⟨0,false,42,8545⟩,⟨0,false,43,7929⟩,⟨0,false,67,8196⟩,⟨0,false,0,-18400⟩]⟩
def leaf15 : Record := ⟨false,false,false,true,[],0,[⟨0,false,3,4291⟩,⟨0,false,15,5098⟩,⟨0,false,56,4325⟩,⟨0,false,51,4881⟩,⟨0,false,25,6013⟩,⟨0,false,61,5557⟩,⟨0,false,12,5847⟩,⟨0,false,26,6993⟩,⟨0,false,31,6803⟩,⟨0,false,62,6442⟩,⟨0,false,64,7619⟩,⟨0,false,34,7665⟩,⟨0,false,35,7513⟩,⟨0,false,28,7545⟩,⟨0,false,65,8411⟩,⟨0,false,36,8425⟩,⟨0,false,72,9259⟩,⟨0,false,88,9439⟩,⟨0,false,98,9075⟩,⟨0,false,74,9387⟩,⟨0,false,90,9801⟩,⟨0,false,100,9271⟩,⟨0,false,104,10813⟩,⟨0,false,103,9671⟩,⟨0,false,91,9780⟩,⟨0,false,75,9681⟩,⟨0,false,97,8969⟩,⟨0,false,41,7214⟩,⟨0,false,42,8588⟩,⟨0,false,37,7014⟩,⟨0,false,67,8563⟩,⟨0,false,16,5544⟩,⟨0,false,17,5330⟩,⟨0,false,69,7313⟩,⟨0,false,33,6652⟩,⟨0,false,2,3192⟩,⟨0,false,0,-18400⟩]⟩
def fork0 : Record := ⟨true,false,false,false,[false,false,false,false,false,false,false,false,false,false,false,false,false],1,[⟨13,false,91,1287⟩,⟨11,true,82,1335⟩]⟩
def fork1 : Record := ⟨true,false,false,true,[false,false,false,false,false,false,false,false,false,false],1,[⟨10,true,81,1754⟩,⟨9,true,36,1730⟩]⟩
def fork2 : Record := ⟨false,true,false,false,[false,false,false,false,false,false,false,false,false,false,false,false],2,[⟨12,false,91,2029⟩,⟨10,true,82,2077⟩,⟨9,true,81,2496⟩,⟨8,true,36,2472⟩]⟩
def fork3 : Record := ⟨true,false,true,false,[false,false,false,false,false,false,false,false,true,false],1,[⟨10,true,81,2334⟩]⟩
def fork4 : Record := ⟨true,false,true,true,[false,false,false,false,false,false,false,false,true,false],1,[⟨10,true,81,2328⟩]⟩
def fork5 : Record := ⟨false,true,false,true,[false,false,false,false,false,false,false,false,true],2,[⟨9,true,81,3076⟩]⟩
def fork6 : Record := ⟨true,false,true,false,[false,false,false,false,false,false,false,false,false,false],3,[⟨10,false,72,1811⟩,⟨8,true,81,3388⟩]⟩
def fork7 : Record := ⟨true,true,true,false,[false,false,false,false,false,false,false,false,true,false],1,[⟨10,true,81,1720⟩,⟨10,false,72,2028⟩]⟩
def fork8 : Record := ⟨true,true,true,false,[false,false,false,false,false,false,false,true,false,true],1,[⟨8,true,64,1720⟩,⟨10,false,72,2028⟩]⟩
def fork9 : Record := ⟨true,true,true,false,[false,false,false,false,false,true,false,true,true],1,[⟨9,true,66,1720⟩,⟨9,false,171,2028⟩]⟩
def fork10 : Record := ⟨true,true,true,true,[false,false,false,false,false,true,false,true,true],1,[⟨9,true,66,2640⟩]⟩
def fork11 : Record := ⟨true,true,true,true,[false,false,false,false,false,true,false,true],2,[⟨8,true,66,3142⟩,⟨8,false,171,2530⟩]⟩
def fork12 : Record := ⟨true,true,true,true,[false,false,false,false,false,false,false,true,false],3,[⟨7,true,64,2222⟩,⟨9,false,72,2530⟩,⟨7,true,66,3644⟩,⟨7,false,171,3032⟩]⟩
def fork13 : Record := ⟨false,true,true,true,[false,false,false,false,false,false,false,false,true],4,[⟨9,true,81,2462⟩,⟨9,false,72,2770⟩,⟨6,true,64,2964⟩,⟨8,false,72,3272⟩,⟨6,true,66,4386⟩,⟨6,false,171,3774⟩]⟩
def fork14 : Record := ⟨true,false,true,true,[false,false,false,false,false,false,false,false,false,false],5,[⟨10,true,81,1905⟩,⟨8,true,81,2774⟩,⟨8,false,72,3082⟩,⟨5,true,64,3276⟩,⟨7,false,72,3584⟩,⟨5,true,66,4698⟩,⟨5,false,171,4086⟩]⟩
def fork15 : Record := ⟨false,true,false,true,[false,false,false,false,false,false,false,false,false],6,[⟨9,false,72,2553⟩,⟨7,true,81,4130⟩,⟨9,true,81,2647⟩,⟨7,false,72,3824⟩,⟨4,true,64,4018⟩,⟨6,false,72,4326⟩,⟨4,true,66,5440⟩,⟨4,false,171,4828⟩]⟩
def fork16 : Record := ⟨false,false,true,false,[false,false,false,false,false,false,false,false,false,false,false],7,[⟨11,false,91,2771⟩,⟨9,true,82,2819⟩,⟨8,true,81,3389⟩,⟨7,true,36,3214⟩,⟨8,false,72,3295⟩,⟨6,true,81,4872⟩,⟨6,false,72,4566⟩,⟨3,true,64,4760⟩,⟨5,false,72,5068⟩,⟨3,true,66,6182⟩,⟨3,false,171,5570⟩]⟩
def fork17 : Record := ⟨true,true,false,false,[false,false,false,false,false,false,false,false,false,false,false,false],1,[⟨12,false,75,272⟩]⟩
def fork18 : Record := ⟨true,true,false,true,[false,false,false,false,false,false,false,false,false,false],1,[⟨10,true,81,697⟩,⟨7,true,31,860⟩]⟩
def fork19 : Record := ⟨false,true,true,false,[false,false,false,false,false,false,false,false,false,false,false],2,[⟨11,false,75,1014⟩,⟨9,true,81,1439⟩,⟨6,true,31,1602⟩]⟩
def fork20 : Record := ⟨true,true,false,true,[false,false,false,false,false,false,false,false,false,true],1,[⟨10,false,72,823⟩]⟩
def fork21 : Record := ⟨true,true,true,false,[false,false,false,false,false,false,false,false,false,false],2,[⟨10,true,81,1720⟩,⟨9,false,72,1325⟩]⟩
def fork22 : Record := ⟨true,true,true,false,[false,false,false,false,false,false,false,false,false,true],1,[⟨9,true,66,1720⟩,⟨10,false,72,2028⟩]⟩
def fork23 : Record := ⟨true,true,true,false,[false,false,false,false,false,false,false,false,true,true],1,[⟨10,false,72,2028⟩]⟩
def fork24 : Record := ⟨true,true,true,false,[false,false,false,false,false,false,false,true,true,true],1,[⟨8,true,64,1720⟩,⟨10,false,72,2028⟩]⟩
def fork25 : Record := ⟨true,true,true,false,[false,false,false,false,false,true,true,true,true],1,[⟨9,true,66,1720⟩,⟨9,false,171,2028⟩]⟩
def fork26 : Record := ⟨true,true,true,true,[false,false,false,false,false,true,true,true,true],1,[⟨9,true,66,2640⟩]⟩
def fork27 : Record := ⟨true,true,true,true,[false,false,false,false,false,true,true,true],2,[⟨8,true,66,3142⟩,⟨8,false,171,2530⟩]⟩
def fork28 : Record := ⟨true,true,true,true,[false,false,false,false,false,false,false,true,true],3,[⟨7,true,64,2222⟩,⟨9,false,72,2530⟩,⟨7,true,66,3644⟩,⟨7,false,171,3032⟩]⟩
def fork29 : Record := ⟨true,true,true,true,[false,false,false,false,false,false,false,false,true],4,[⟨9,false,72,2530⟩,⟨6,true,64,2724⟩,⟨8,false,72,3032⟩,⟨6,true,66,4146⟩,⟨6,false,171,3534⟩]⟩
def fork30 : Record := ⟨true,true,true,true,[false,false,false,false,false,false,false,false,false],5,[⟨8,true,66,2222⟩,⟨9,false,72,2530⟩,⟨8,false,72,3032⟩,⟨5,true,64,3226⟩,⟨7,false,72,3534⟩,⟨5,true,66,4648⟩,⟨5,false,171,4036⟩]⟩
def fork31 : Record := ⟨false,true,true,true,[false,false,false,false,false,false,false,false,false],6,[⟨9,true,81,2462⟩,⟨8,false,72,3272⟩,⟨7,true,66,2964⟩,⟨7,false,72,3774⟩,⟨4,true,64,3968⟩,⟨6,false,72,4276⟩,⟨4,true,66,5390⟩,⟨4,false,171,4778⟩]⟩
def fork32 : Record := ⟨false,false,true,true,[false,false,false,false,false,false,false,false,false,false],7,[⟨10,false,75,1756⟩,⟨8,true,81,3204⟩,⟨5,true,31,2344⟩,⟨7,false,72,4014⟩,⟨6,true,66,3706⟩,⟨6,false,72,4516⟩,⟨3,true,64,4710⟩,⟨5,false,72,5018⟩,⟨3,true,66,6132⟩,⟨3,false,171,5520⟩]⟩
def fork33 : Record := ⟨false,false,false,true,[false,false,false,false,false,false,false,false,false,false],8,[⟨10,false,91,3513⟩,⟨8,true,82,3561⟩,⟨7,true,81,4131⟩,⟨6,true,36,3956⟩,⟨7,false,72,4037⟩,⟨5,true,81,5614⟩,⟨5,false,72,5308⟩,⟨2,true,64,5502⟩,⟨4,false,72,5810⟩,⟨2,true,66,6924⟩,⟨2,false,171,6312⟩,⟨9,false,75,2498⟩,⟨4,true,31,3086⟩,⟨6,false,72,4756⟩,⟨5,true,66,4448⟩]⟩
def fork34 : Record := ⟨false,false,false,false,[false,false,false,false,false,false,false,false,false,false,false,false,false],9,[⟨13,false,91,1717⟩,⟨9,false,91,4255⟩,⟨7,true,82,4303⟩,⟨6,true,81,4873⟩,⟨5,true,36,4698⟩,⟨6,false,72,4779⟩,⟨4,true,81,6356⟩,⟨4,false,72,6050⟩,⟨1,true,64,6244⟩,⟨3,false,72,6552⟩,⟨1,true,66,7666⟩,⟨1,false,171,7054⟩,⟨8,false,75,3240⟩,⟨3,true,31,3828⟩,⟨5,false,72,5498⟩,⟨4,true,66,5190⟩]⟩
def fork35 : Record := ⟨false,true,true,false,[false,false,false,false,false,false,false,false,false,true],1,[⟨10,false,72,2268⟩]⟩
def fork36 : Record := ⟨true,false,true,true,[false,false,false,false,false,false,false,false,false],5,[⟨9,false,72,2580⟩,⟨8,true,81,2774⟩,⟨8,false,72,3082⟩,⟨5,true,64,3276⟩,⟨7,false,72,3584⟩,⟨5,true,66,4698⟩,⟨5,false,171,4086⟩]⟩
def fork37 : Record := ⟨false,true,false,true,[false,false,false,false,false,false,false,false,false],6,[⟨9,false,72,2553⟩,⟨7,true,81,4130⟩,⟨8,false,72,3322⟩,⟨7,false,72,3824⟩,⟨4,true,64,4018⟩,⟨6,false,72,4326⟩,⟨4,true,66,5440⟩,⟨4,false,171,4828⟩]⟩
def fork38 : Record := ⟨false,false,true,false,[false,false,false,false,false,false,false,false,false,false,false],7,[⟨11,false,91,2771⟩,⟨9,true,82,2819⟩,⟨8,true,81,3238⟩,⟨7,true,36,3214⟩,⟨8,false,72,3295⟩,⟨6,true,81,4872⟩,⟨7,false,72,4064⟩,⟨6,false,72,4566⟩,⟨3,true,64,4760⟩,⟨5,false,72,5068⟩,⟨3,true,66,6182⟩,⟨3,false,171,5570⟩]⟩
def fork39 : Record := ⟨false,false,false,true,[false,false,false,false,false,false,false,false,false,false],8,[⟨10,false,91,3513⟩,⟨8,true,82,3561⟩,⟨7,true,81,3980⟩,⟨6,true,36,3956⟩,⟨7,false,72,4037⟩,⟨5,true,81,5614⟩,⟨6,false,72,4806⟩,⟨5,false,72,5308⟩,⟨2,true,64,5502⟩,⟨4,false,72,5810⟩,⟨2,true,66,6924⟩,⟨2,false,171,6312⟩,⟨9,false,75,2498⟩,⟨4,true,31,3086⟩,⟨5,true,66,4448⟩]⟩
def fork40 : Record := ⟨false,false,false,false,[false,false,false,false,false,false,false,false,false,false,false,false],10,[⟨12,false,91,2459⟩,⟨8,false,91,4997⟩,⟨6,true,82,5045⟩,⟨5,true,81,5615⟩,⟨4,true,36,5440⟩,⟨5,false,72,5548⟩,⟨3,true,81,7098⟩,⟨3,false,72,6792⟩,⟨0,true,64,6986⟩,⟨2,false,72,7294⟩,⟨0,true,66,8408⟩,⟨0,false,171,7796⟩,⟨7,false,75,3982⟩,⟨2,true,31,4570⟩,⟨4,false,72,6240⟩,⟨3,true,66,5932⟩,⟨9,false,91,4255⟩,⟨7,true,82,4303⟩,⟨6,true,81,4722⟩,⟨5,true,36,4698⟩,⟨6,false,72,4779⟩,⟨4,true,81,6356⟩,⟨1,true,64,6244⟩,⟨1,true,66,7666⟩,⟨1,false,171,7054⟩,⟨8,false,75,3240⟩,⟨3,true,31,3828⟩,⟨4,true,66,5190⟩]⟩
def fork41 : Record := ⟨false,false,false,false,[false,false,false,false,false,false,false,false,false,false,false,false],11,[⟨12,false,90,1550⟩,⟨10,true,81,1138⟩,⟨11,false,91,3201⟩,⟨7,false,91,5739⟩,⟨5,true,82,5787⟩,⟨4,true,81,6357⟩,⟨3,true,36,6182⟩,⟨4,false,72,6290⟩,⟨2,true,81,7840⟩,⟨2,false,72,7534⟩,⟨1,false,72,8036⟩,⟨6,false,75,4724⟩,⟨1,true,31,5312⟩,⟨3,false,72,6982⟩,⟨2,true,66,6674⟩,⟨8,false,91,4997⟩,⟨6,true,82,5045⟩,⟨5,true,81,5464⟩,⟨4,true,36,5440⟩,⟨5,false,72,5548⟩,⟨3,true,81,7098⟩,⟨0,true,64,6986⟩,⟨0,true,66,8408⟩,⟨0,false,171,7796⟩,⟨7,false,75,3982⟩,⟨2,true,31,4570⟩,⟨3,true,66,5932⟩,⟨9,false,91,4255⟩,⟨7,true,82,4303⟩,⟨6,true,81,4722⟩,⟨5,true,36,4698⟩,⟨6,false,72,4779⟩,⟨1,true,64,6244⟩,⟨1,true,66,7666⟩,⟨1,false,171,7054⟩,⟨8,false,75,3240⟩,⟨3,true,31,3828⟩,⟨4,true,66,5190⟩]⟩
def fork42 : Record := ⟨true,false,true,false,[false,false,false,false,false,false,false,false,false,false,false,true,false],1,[⟨13,false,91,1636⟩,⟨9,false,171,2237⟩]⟩
def fork43 : Record := ⟨false,true,false,true,[false,false,false,false,false,false,false,false,false,false,false,true],2,[⟨12,false,91,2378⟩,⟨8,false,171,2979⟩,⟨9,true,81,3070⟩]⟩
def fork44 : Record := ⟨true,false,true,false,[false,false,false,false,false,false,false,false,false,false,false],3,[⟨11,false,74,1782⟩,⟨11,false,91,2690⟩,⟨7,false,171,3291⟩,⟨8,true,81,3382⟩]⟩
def fork45 : Record := ⟨false,true,false,true,[false,false,false,false,false,false,false,false,false,false],6,[⟨10,false,74,2524⟩,⟨10,false,91,3432⟩,⟨6,false,171,4033⟩,⟨7,true,81,4124⟩,⟨8,false,72,3322⟩,⟨7,false,72,3824⟩,⟨4,true,64,4018⟩,⟨6,false,72,4326⟩,⟨4,true,66,5440⟩,⟨4,false,171,4828⟩]⟩
def fork46 : Record := ⟨false,false,true,false,[false,false,false,false,false,false,false,false,false,false,false],7,[⟨11,false,91,2771⟩,⟨9,true,82,2819⟩,⟨8,true,81,3238⟩,⟨7,true,36,3214⟩,⟨9,false,74,3266⟩,⟨9,false,91,4174⟩,⟨5,false,171,4775⟩,⟨6,true,81,4866⟩,⟨7,false,72,4064⟩,⟨6,false,72,4566⟩,⟨3,true,64,4760⟩,⟨5,false,72,5068⟩,⟨3,true,66,6182⟩,⟨3,false,171,5570⟩]⟩
def fork47 : Record := ⟨false,false,false,true,[false,false,false,false,false,false,false,false,false,false],8,[⟨10,false,91,3513⟩,⟨8,true,82,3561⟩,⟨7,true,81,3980⟩,⟨6,true,36,3956⟩,⟨8,false,74,4008⟩,⟨8,false,91,4916⟩,⟨4,false,171,5517⟩,⟨5,true,81,5608⟩,⟨6,false,72,4806⟩,⟨5,false,72,5308⟩,⟨2,true,64,5502⟩,⟨4,false,72,5810⟩,⟨2,true,66,6924⟩,⟨2,false,171,6312⟩,⟨9,false,75,2498⟩,⟨4,true,31,3086⟩,⟨5,true,66,4448⟩]⟩
def fork48 : Record := ⟨false,false,false,false,[false,false,false,false,false,false,false,false,false,false,false],12,[⟨11,false,74,1750⟩,⟨10,true,81,1138⟩,⟨11,false,90,2292⟩,⟨9,true,81,1880⟩,⟨10,false,91,3943⟩,⟨6,false,91,6481⟩,⟨4,true,82,6529⟩,⟨3,true,81,7099⟩,⟨2,true,36,6924⟩,⟨3,false,72,7032⟩,⟨1,true,81,8582⟩,⟨1,false,72,8276⟩,⟨0,false,72,8778⟩,⟨5,false,75,5466⟩,⟨0,true,31,6054⟩,⟨2,false,72,7724⟩,⟨1,true,66,7666⟩,⟨7,false,91,5739⟩,⟨5,true,82,5787⟩,⟨4,true,81,6350⟩,⟨3,true,36,6182⟩,⟨4,false,72,6290⟩,⟨2,true,81,7840⟩,⟨6,false,75,4724⟩,⟨1,true,31,5312⟩,⟨2,true,66,6674⟩,⟨8,false,91,4997⟩,⟨6,true,82,5045⟩,⟨5,true,81,5464⟩,⟨4,true,36,5440⟩,⟨5,false,72,5548⟩,⟨0,true,64,6986⟩,⟨0,true,66,8408⟩,⟨0,false,171,7796⟩,⟨7,false,75,3982⟩,⟨2,true,31,4570⟩,⟨3,true,66,5932⟩,⟨9,false,91,4255⟩,⟨7,true,82,4303⟩,⟨6,true,81,4722⟩,⟨5,true,36,4698⟩,⟨7,false,74,4750⟩,⟨3,false,171,6259⟩,⟨1,true,64,6244⟩,⟨1,false,171,7054⟩,⟨8,false,75,3240⟩,⟨3,true,31,3828⟩,⟨4,true,66,5190⟩]⟩
def fork49 : Record := ⟨true,false,false,true,[false,false,false,false,false,false,false,false,false,false],1,[⟨10,false,72,1934⟩,⟨10,false,42,1854⟩]⟩
def fork50 : Record := ⟨false,true,false,false,[false,false,false,false,false,false,false,false,false,false,false,false],2,[⟨12,false,91,2029⟩,⟨10,true,82,2077⟩,⟨9,false,72,2676⟩,⟨9,false,42,2596⟩]⟩
def fork51 : Record := ⟨true,true,true,true,[false,false,false,true,false,true,false],1,[⟨7,true,31,2640⟩]⟩
def fork52 : Record := ⟨false,true,true,true,[false,false,false,false,true,false,true],2,[⟨7,false,26,2828⟩,⟨6,true,31,3382⟩]⟩
def fork53 : Record := ⟨true,false,true,true,[false,false,false,false,false,false,false,false,true,false],3,[⟨10,true,81,1905⟩,⟨6,false,26,3140⟩,⟨5,true,31,3694⟩]⟩
def fork54 : Record := ⟨false,true,false,true,[false,false,false,false,false,false,false,false,false,false,false,true],4,[⟨12,false,91,2378⟩,⟨8,false,171,2979⟩,⟨9,true,81,2647⟩,⟨5,false,26,3882⟩,⟨4,true,31,4436⟩]⟩
def fork55 : Record := ⟨true,false,true,false,[false,false,false,false,false,false,false,false,false,false,false],5,[⟨10,false,72,1811⟩,⟨11,false,91,2690⟩,⟨7,false,171,3291⟩,⟨8,true,81,2959⟩,⟨4,false,26,4194⟩,⟨3,true,31,4748⟩]⟩
def fork56 : Record := ⟨false,true,false,true,[false,false,false,false,false,false,false,false,false,false],6,[⟨9,false,72,2553⟩,⟨10,false,91,3432⟩,⟨6,false,171,4033⟩,⟨7,true,81,3701⟩,⟨3,false,26,4936⟩,⟨2,true,31,5490⟩,⟨8,false,72,3322⟩,⟨7,false,72,3824⟩,⟨4,true,64,4018⟩,⟨6,false,72,4326⟩,⟨4,true,66,5440⟩,⟨4,false,171,4828⟩]⟩
def fork57 : Record := ⟨false,false,true,false,[false,false,false,false,false,false,false,false,false,false,false],7,[⟨11,false,91,2771⟩,⟨9,true,82,2819⟩,⟨8,false,72,3418⟩,⟨8,false,42,3338⟩,⟨9,false,91,4174⟩,⟨5,false,171,4775⟩,⟨6,true,81,4443⟩,⟨2,false,26,5678⟩,⟨1,true,31,6232⟩,⟨7,false,72,4064⟩,⟨6,false,72,4566⟩,⟨3,true,64,4760⟩,⟨5,false,72,5068⟩,⟨3,true,66,6182⟩,⟨3,false,171,5570⟩]⟩
def fork58 : Record := ⟨false,false,false,true,[false,false,false,false,false,false,false,false,false,false],8,[⟨10,false,91,3513⟩,⟨8,true,82,3561⟩,⟨7,false,72,4160⟩,⟨7,false,42,4080⟩,⟨8,false,91,4916⟩,⟨4,false,171,5517⟩,⟨5,true,81,5185⟩,⟨1,false,26,6420⟩,⟨0,true,31,6974⟩,⟨6,false,72,4806⟩,⟨5,false,72,5308⟩,⟨2,true,64,5502⟩,⟨4,false,72,5810⟩,⟨2,true,66,6924⟩,⟨2,false,171,6312⟩,⟨9,false,75,2498⟩,⟨7,true,81,3946⟩,⟨4,true,31,3086⟩,⟨5,true,66,4448⟩]⟩
def fork59 : Record := ⟨false,false,false,false,[false,false,false,false,false,false,false,false,false,false],13,[⟨10,true,81,1320⟩,⟨10,false,72,1950⟩,⟨10,false,74,2492⟩,⟨9,true,81,1880⟩,⟨10,false,90,3034⟩,⟨8,true,81,2622⟩,⟨9,false,91,4685⟩,⟨5,false,91,7223⟩,⟨3,true,82,7271⟩,⟨2,true,81,7841⟩,⟨1,true,36,7666⟩,⟨2,false,72,7774⟩,⟨0,true,81,9324⟩,⟨0,false,72,9018⟩,⟨4,false,75,6208⟩,⟨1,false,72,8466⟩,⟨0,true,66,8408⟩,⟨6,false,91,6481⟩,⟨4,true,82,6529⟩,⟨3,true,81,7092⟩,⟨2,true,36,6924⟩,⟨3,false,72,7032⟩,⟨1,true,81,8582⟩,⟨5,false,75,5466⟩,⟨0,true,31,6054⟩,⟨1,true,66,7666⟩,⟨7,false,91,5739⟩,⟨5,true,82,5787⟩,⟨4,true,81,6206⟩,⟨3,true,36,6182⟩,⟨4,false,72,6290⟩,⟨6,false,75,4724⟩,⟨1,true,31,5312⟩,⟨2,true,66,6674⟩,⟨8,false,91,4997⟩,⟨6,true,82,5045⟩,⟨5,true,81,5464⟩,⟨4,true,36,5440⟩,⟨6,false,74,5492⟩,⟨2,false,171,7001⟩,⟨0,true,64,6986⟩,⟨0,false,171,7796⟩,⟨7,false,75,3982⟩,⟨2,true,31,4570⟩,⟨3,true,66,5932⟩,⟨7,true,82,4303⟩,⟨6,false,72,4902⟩,⟨6,false,42,4822⟩,⟨3,false,171,6259⟩,⟨0,false,26,7162⟩,⟨5,false,72,5548⟩,⟨1,true,64,6244⟩,⟨1,false,171,7054⟩,⟨8,false,75,3240⟩,⟨6,true,81,4688⟩,⟨3,true,31,3828⟩,⟨4,true,66,5190⟩]⟩
def fork60 : Record := ⟨true,false,true,false,[false,false,false,false,false,false,false,false,false,true,false],1,[⟨11,false,74,1782⟩,⟨10,false,72,2237⟩]⟩
def fork61 : Record := ⟨true,false,true,true,[false,false,false,false,false,true,false],1,[⟨7,true,31,2402⟩]⟩
def fork62 : Record := ⟨false,true,false,true,[false,false,false,false,false,false,false,false,false,true],2,[⟨10,false,74,2524⟩,⟨9,false,72,2979⟩,⟨6,true,31,3144⟩]⟩
def fork63 : Record := ⟨true,false,true,false,[false,false,false,false,false,false,false,false,false,false],3,[⟨10,false,72,1811⟩,⟨9,false,74,2836⟩,⟨8,false,72,3291⟩,⟨5,true,31,3456⟩]⟩
def fork64 : Record := ⟨true,true,true,true,[false,false,false,false,false,true,false,true,true],1,[⟨9,false,171,2734⟩]⟩
def fork65 : Record := ⟨true,true,true,true,[false,false,false,false,false,true,false,true],2,[⟨7,false,26,2588⟩,⟨8,false,171,3236⟩]⟩
def fork66 : Record := ⟨true,true,true,true,[false,false,false,false,false,false,false,true,false],3,[⟨7,true,64,2222⟩,⟨9,false,72,2530⟩,⟨6,false,26,3090⟩,⟨7,false,171,3738⟩]⟩
def fork67 : Record := ⟨false,true,true,true,[false,false,false,false,false,false,false,false,true],4,[⟨9,true,81,2462⟩,⟨9,false,72,2770⟩,⟨6,true,64,2964⟩,⟨8,false,72,3272⟩,⟨5,false,26,3832⟩,⟨6,false,171,4480⟩]⟩
def fork68 : Record := ⟨true,false,true,true,[false,false,false,false,false,false,false,false,false],5,[⟨9,false,72,2580⟩,⟨8,true,81,2774⟩,⟨8,false,72,3082⟩,⟨5,true,64,3276⟩,⟨7,false,72,3584⟩,⟨4,false,26,4144⟩,⟨5,false,171,4792⟩]⟩
def fork69 : Record := ⟨false,true,false,true,[false,false,false,false,false,false,false,false,false],6,[⟨9,false,72,2553⟩,⟨8,false,74,3578⟩,⟨7,false,72,4033⟩,⟨4,true,31,4198⟩,⟨8,false,72,3322⟩,⟨7,true,81,3516⟩,⟨4,true,64,4018⟩,⟨6,false,72,4326⟩,⟨3,false,26,4886⟩,⟨4,false,171,5534⟩]⟩
def fork70 : Record := ⟨false,false,true,false,[false,false,false,false,false,false,false,false,false,false,false],7,[⟨11,false,91,2771⟩,⟨9,true,82,2819⟩,⟨8,false,72,3418⟩,⟨8,false,42,3338⟩,⟨7,false,74,4320⟩,⟨6,false,72,4775⟩,⟨3,true,31,4940⟩,⟨7,false,72,4064⟩,⟨6,true,81,4258⟩,⟨3,true,64,4760⟩,⟨5,false,72,5068⟩,⟨2,false,26,5628⟩,⟨3,false,171,6276⟩]⟩
def fork71 : Record := ⟨true,true,true,false,[false,false,false,false,false,false,false,false,false],2,[⟨9,false,36,1895⟩,⟨9,false,72,1325⟩]⟩
def fork72 : Record := ⟨false,true,true,true,[false,false,false,false,false,false,false,false],6,[⟨8,false,36,2637⟩,⟨8,false,72,3272⟩,⟨7,true,66,2964⟩,⟨7,false,72,3774⟩,⟨4,true,64,3968⟩,⟨6,false,72,4276⟩,⟨4,true,66,5390⟩,⟨4,false,171,4778⟩]⟩
def fork73 : Record := ⟨false,false,true,true,[false,false,false,false,false,false,false,false,false,false],7,[⟨10,false,75,1756⟩,⟨8,true,81,2181⟩,⟨5,true,31,2344⟩,⟨7,false,36,3379⟩,⟨7,false,72,4014⟩,⟨6,true,66,3706⟩,⟨6,false,72,4516⟩,⟨3,true,64,4710⟩,⟨5,false,72,5018⟩,⟨3,true,66,6132⟩,⟨3,false,171,5520⟩]⟩
def fork74 : Record := ⟨false,false,false,true,[false,false,false,false,false,false,false,false,false,false],8,[⟨10,false,91,3513⟩,⟨8,true,82,3561⟩,⟨7,false,72,4160⟩,⟨7,false,42,4080⟩,⟨6,false,74,5062⟩,⟨5,false,72,5517⟩,⟨2,true,31,5682⟩,⟨6,false,72,4806⟩,⟨5,true,81,5000⟩,⟨2,true,64,5502⟩,⟨4,false,72,5810⟩,⟨1,false,26,6370⟩,⟨2,false,171,7018⟩,⟨9,false,75,2498⟩,⟨7,true,81,2923⟩,⟨4,true,31,3086⟩,⟨6,false,36,4121⟩,⟨5,true,66,4448⟩,⟨2,true,66,6874⟩]⟩
def fork75 : Record := ⟨false,false,false,false,[false,false,false,false,false,false,false,false,false,false,false,false],14,[⟨12,false,90,1550⟩,⟨10,true,81,1904⟩,⟨9,false,36,796⟩,⟨9,true,81,2062⟩,⟨9,false,72,2692⟩,⟨9,false,74,3234⟩,⟨8,true,81,2622⟩,⟨9,false,90,3776⟩,⟨7,true,81,3364⟩,⟨8,false,91,5427⟩,⟨4,false,91,7965⟩,⟨2,true,82,8013⟩,⟨1,true,81,8583⟩,⟨0,true,36,8408⟩,⟨1,false,72,8516⟩,⟨3,false,75,6950⟩,⟨0,false,72,9208⟩,⟨5,false,91,7223⟩,⟨3,true,82,7271⟩,⟨2,true,81,7834⟩,⟨1,true,36,7666⟩,⟨2,false,72,7774⟩,⟨0,true,81,9324⟩,⟨4,false,75,6208⟩,⟨0,true,66,8408⟩,⟨6,false,91,6481⟩,⟨4,true,82,6529⟩,⟨3,true,81,6948⟩,⟨2,true,36,6924⟩,⟨3,false,72,7032⟩,⟨5,false,75,5466⟩,⟨0,true,31,6054⟩,⟨1,true,66,7616⟩,⟨7,false,91,5739⟩,⟨5,true,82,5787⟩,⟨4,true,81,6206⟩,⟨3,true,36,6182⟩,⟨5,false,74,6234⟩,⟨1,false,171,7760⟩,⟨6,false,75,4724⟩,⟨1,true,31,6424⟩,⟨2,true,66,6674⟩,⟨6,true,82,5045⟩,⟨5,false,72,5644⟩,⟨5,false,42,5564⟩,⟨2,false,171,7001⟩,⟨4,false,72,6290⟩,⟨0,true,64,6986⟩,⟨0,false,171,7796⟩,⟨7,false,75,3982⟩,⟨5,true,81,5430⟩,⟨2,true,31,4570⟩,⟨3,true,66,5932⟩,⟨9,false,91,4255⟩,⟨7,true,82,4303⟩,⟨6,false,72,4902⟩,⟨6,false,42,4822⟩,⟨1,true,64,6244⟩,⟨0,false,26,7112⟩,⟨8,false,75,3240⟩,⟨6,true,81,3665⟩,⟨3,true,31,3828⟩,⟨5,false,36,4863⟩,⟨4,true,66,5190⟩]⟩
def fork76 : Record := ⟨true,false,false,true,[false,false,false,false,false,false,false,false,false,false,false],1,[⟨11,false,74,1785⟩,⟨9,false,36,1854⟩]⟩
def fork77 : Record := ⟨false,true,false,false,[false,false,false,false,false,false,false,false,false,false,false,false],2,[⟨12,false,91,2029⟩,⟨10,true,82,2077⟩,⟨10,false,74,2527⟩,⟨8,false,36,2596⟩]⟩
def fork78 : Record := ⟨false,true,false,true,[false,false,false,false,false,false,false,false,false,true],4,[⟨10,false,74,2524⟩,⟨9,false,72,2979⟩,⟨9,true,81,2647⟩,⟨5,false,26,3882⟩,⟨4,true,31,4436⟩]⟩
def fork79 : Record := ⟨true,false,true,false,[false,false,false,false,false,false,false,false,false,false],5,[⟨10,false,72,1811⟩,⟨9,false,74,2836⟩,⟨8,false,72,3291⟩,⟨8,true,81,2959⟩,⟨4,false,26,4194⟩,⟨3,true,31,4748⟩]⟩
def fork80 : Record := ⟨false,true,false,true,[false,false,false,false,false,false,false,false,false],6,[⟨9,false,72,2553⟩,⟨8,false,74,3578⟩,⟨7,false,72,4033⟩,⟨7,true,81,3701⟩,⟨3,false,26,4936⟩,⟨2,true,31,5490⟩,⟨8,false,72,3322⟩,⟨4,true,64,4018⟩,⟨6,false,72,4326⟩,⟨4,false,171,5534⟩]⟩
def fork81 : Record := ⟨false,false,true,false,[false,false,false,false,false,false,false,false,false,false,false],7,[⟨11,false,91,2771⟩,⟨9,true,82,2819⟩,⟨9,false,74,3269⟩,⟨7,false,36,3338⟩,⟨8,false,72,3295⟩,⟨7,false,74,4320⟩,⟨6,false,72,4775⟩,⟨6,true,81,4443⟩,⟨2,false,26,5678⟩,⟨1,true,31,6232⟩,⟨7,false,72,4064⟩,⟨3,true,64,4760⟩,⟨5,false,72,5068⟩,⟨3,false,171,6276⟩]⟩
def fork82 : Record := ⟨true,true,true,false,[false,false,false,false,false,false,false,false,false,true],1,[⟨10,false,72,2028⟩]⟩
def fork83 : Record := ⟨true,true,true,true,[false,false,false,false,false,false,false,false,true,true,true,true],1,[⟨12,false,75,2734⟩]⟩
def fork84 : Record := ⟨true,true,true,true,[false,false,false,false,false,false,false,false,true,true,true],2,[⟨7,false,26,2588⟩,⟨11,false,75,3236⟩]⟩
def fork85 : Record := ⟨true,true,true,true,[false,false,false,false,false,false,false,false,true,true],3,[⟨7,true,64,2222⟩,⟨9,false,72,2530⟩,⟨6,false,26,3090⟩,⟨10,false,75,3738⟩]⟩
def fork86 : Record := ⟨true,true,true,true,[false,false,false,false,false,false,false,false,true],4,[⟨9,false,72,2530⟩,⟨6,true,64,2724⟩,⟨8,false,72,3032⟩,⟨5,false,26,3592⟩,⟨9,false,75,4240⟩]⟩
def fork87 : Record := ⟨true,true,true,true,[false,false,false,false,false,false,false,false,false],5,[⟨9,false,72,2530⟩,⟨8,false,72,3032⟩,⟨5,true,64,3226⟩,⟨7,false,72,3534⟩,⟨4,false,26,4094⟩,⟨8,false,75,4742⟩]⟩
def fork88 : Record := ⟨false,true,true,true,[false,false,false,false,false,false,false,false],6,[⟨8,false,36,2637⟩,⟨8,false,72,3272⟩,⟨7,false,72,3774⟩,⟨4,true,64,3968⟩,⟨6,false,72,4276⟩,⟨3,false,26,4836⟩,⟨7,false,75,5484⟩]⟩
def fork89 : Record := ⟨false,false,true,true,[false,false,false,false,false,false,false,false,false,false],7,[⟨10,false,75,1756⟩,⟨8,true,81,2181⟩,⟨5,true,31,2344⟩,⟨7,false,36,3379⟩,⟨7,false,72,4014⟩,⟨6,false,72,4516⟩,⟨3,true,64,4710⟩,⟨5,false,72,5018⟩,⟨2,false,26,5578⟩,⟨6,false,75,6226⟩]⟩
def fork90 : Record := ⟨false,false,false,true,[false,false,false,false,false,false,false,false,false,false],8,[⟨10,false,91,3513⟩,⟨8,true,82,3561⟩,⟨8,false,74,4011⟩,⟨6,false,36,4121⟩,⟨7,false,72,4037⟩,⟨6,false,74,5062⟩,⟨5,false,72,5517⟩,⟨5,true,81,5185⟩,⟨1,false,26,6420⟩,⟨0,true,31,6974⟩,⟨6,false,72,4806⟩,⟨2,true,64,5502⟩,⟨4,false,72,5810⟩,⟨2,false,171,7018⟩,⟨9,false,75,2498⟩,⟨7,true,81,2923⟩,⟨4,true,31,3086⟩,⟨5,false,75,6968⟩]⟩
def fork91 : Record := ⟨false,false,false,false,[false,false,false,false,false,false,false,false,false,false,false],15,[⟨11,false,74,1750⟩,⟨10,true,81,1750⟩,⟨9,false,36,1716⟩,⟨9,true,36,1854⟩,⟨11,false,90,2292⟩,⟨9,true,81,2646⟩,⟨8,false,36,1538⟩,⟨8,true,81,2804⟩,⟨8,false,72,3434⟩,⟨8,false,74,3976⟩,⟨7,true,81,3364⟩,⟨8,false,90,4518⟩,⟨6,true,81,4106⟩,⟨7,false,91,6169⟩,⟨3,false,91,8707⟩,⟨1,true,82,8755⟩,⟨0,true,81,9325⟩,⟨0,false,72,9258⟩,⟨2,false,75,7692⟩,⟨4,false,91,7965⟩,⟨2,true,82,8013⟩,⟨1,true,81,8576⟩,⟨0,true,36,8408⟩,⟨1,false,72,8516⟩,⟨3,false,75,6950⟩,⟨5,false,91,7223⟩,⟨3,true,82,7271⟩,⟨2,true,81,7690⟩,⟨1,true,36,7666⟩,⟨2,false,72,7774⟩,⟨4,false,75,7710⟩,⟨0,true,66,8358⟩,⟨6,false,91,6481⟩,⟨4,true,82,6529⟩,⟨3,true,81,6948⟩,⟨2,true,36,6924⟩,⟨4,false,74,6976⟩,⟨0,false,171,8502⟩,⟨5,false,75,5466⟩,⟨0,true,31,7166⟩,⟨1,true,66,7416⟩,⟨5,true,82,5787⟩,⟨4,false,72,6386⟩,⟨4,false,42,6306⟩,⟨1,false,171,7760⟩,⟨3,false,72,7032⟩,⟨6,false,75,4724⟩,⟨4,true,81,6172⟩,⟨1,true,31,5312⟩,⟨2,true,66,6674⟩,⟨8,false,91,4997⟩,⟨6,true,82,5045⟩,⟨5,false,72,5644⟩,⟨5,false,42,5564⟩,⟨0,true,64,6986⟩,⟨7,false,75,3982⟩,⟨5,true,81,4407⟩,⟨2,true,31,4570⟩,⟨4,false,36,5605⟩,⟨3,true,66,5932⟩,⟨9,false,91,4255⟩,⟨7,true,82,4303⟩,⟨7,false,74,4753⟩,⟨5,false,36,4863⟩,⟨6,false,72,4779⟩,⟨5,false,74,5804⟩,⟨0,false,26,7162⟩,⟨1,true,64,6244⟩,⟨8,false,75,3240⟩,⟨3,true,31,3828⟩]⟩
def fork92 : Record := ⟨false,true,true,true,[false,false,false,false,false,false,false,true,false,true],2,[⟨10,false,72,2828⟩,⟨6,true,31,3382⟩]⟩
def fork93 : Record := ⟨true,false,true,true,[false,false,false,false,false,false,false,true,false],3,[⟨9,false,36,2138⟩,⟨9,false,72,3140⟩,⟨5,true,31,3694⟩]⟩
def fork94 : Record := ⟨false,true,false,true,[false,false,false,false,false,false,false,false,false,true],4,[⟨10,false,74,2524⟩,⟨9,false,72,2979⟩,⟨8,false,36,2880⟩,⟨8,false,72,3882⟩,⟨4,true,31,4436⟩]⟩
def fork95 : Record := ⟨true,false,true,false,[false,false,false,false,false,false,false,false,false,false],5,[⟨10,false,72,1811⟩,⟨9,false,74,2836⟩,⟨8,false,72,3291⟩,⟨7,false,36,3192⟩,⟨7,false,72,4194⟩,⟨3,true,31,4748⟩]⟩
def fork96 : Record := ⟨true,true,true,true,[false,false,false,false,false,false,true,false,true,true],1,[⟨10,false,72,2734⟩]⟩
def fork97 : Record := ⟨true,true,true,true,[false,false,false,false,false,false,false,true,false,true],2,[⟨10,false,72,2588⟩,⟨9,false,72,3236⟩]⟩
def fork98 : Record := ⟨true,true,true,true,[false,false,false,false,false,false,false,true,false],3,[⟨7,true,64,2222⟩,⟨9,false,72,3090⟩,⟨8,false,72,3738⟩]⟩
def fork99 : Record := ⟨false,true,true,true,[false,false,false,false,false,false,false,false,true],4,[⟨9,true,81,2462⟩,⟨9,false,72,2770⟩,⟨6,true,64,2964⟩,⟨8,false,72,3832⟩,⟨7,false,72,4480⟩]⟩
def fork100 : Record := ⟨true,false,true,true,[false,false,false,false,false,false,false,false,false],5,[⟨9,false,72,2580⟩,⟨8,true,81,2774⟩,⟨8,false,72,3082⟩,⟨5,true,64,3276⟩,⟨7,false,72,4144⟩,⟨6,false,72,4792⟩]⟩
def fork101 : Record := ⟨false,true,false,true,[false,false,false,false,false,false,false,false,false],6,[⟨9,false,72,2553⟩,⟨8,false,74,3578⟩,⟨7,false,72,4033⟩,⟨6,false,36,3934⟩,⟨6,false,72,4936⟩,⟨2,true,31,5490⟩,⟨8,false,72,3322⟩,⟨7,true,81,3516⟩,⟨4,true,64,4018⟩,⟨5,false,72,5534⟩]⟩
def fork102 : Record := ⟨false,false,true,false,[false,false,false,false,false,false,false,false,false,false,false],7,[⟨11,false,91,2771⟩,⟨9,true,82,2819⟩,⟨8,false,72,3418⟩,⟨8,false,42,3338⟩,⟨7,false,74,4320⟩,⟨6,false,72,4775⟩,⟨5,false,36,4676⟩,⟨5,false,72,5678⟩,⟨1,true,31,6232⟩,⟨7,false,72,4064⟩,⟨6,true,81,4258⟩,⟨3,true,64,4760⟩,⟨4,false,72,6276⟩]⟩
def fork103 : Record := ⟨true,true,true,false,[false,false,false,false,false,false,false,false,false,false],2,[⟨10,false,42,1895⟩,⟨9,false,72,1325⟩]⟩
def fork104 : Record := ⟨false,true,true,true,[false,false,false,false,false,false,false,false,false],6,[⟨9,false,42,2637⟩,⟨8,false,72,3272⟩,⟨7,false,72,3774⟩,⟨4,true,64,3968⟩,⟨6,false,72,4276⟩,⟨3,false,26,4836⟩,⟨7,false,75,5484⟩]⟩
def fork105 : Record := ⟨false,false,true,true,[false,false,false,false,false,false,false,false,false,false],7,[⟨10,false,75,1756⟩,⟨8,true,81,2181⟩,⟨5,true,31,2344⟩,⟨8,false,42,3379⟩,⟨7,false,72,4014⟩,⟨6,false,72,4516⟩,⟨3,true,64,4710⟩,⟨5,false,72,5018⟩,⟨2,false,26,5578⟩,⟨6,false,75,6226⟩]⟩
def fork106 : Record := ⟨false,false,false,true,[false,false,false,false,false,false,false,false,false,false],8,[⟨10,false,91,3513⟩,⟨8,true,82,3561⟩,⟨7,false,72,4160⟩,⟨7,false,42,4121⟩,⟨6,false,74,5062⟩,⟨5,false,72,5517⟩,⟨4,false,36,5418⟩,⟨4,false,72,6420⟩,⟨0,true,31,6974⟩,⟨6,false,72,4806⟩,⟨5,true,81,5000⟩,⟨2,true,64,5502⟩,⟨3,false,72,7018⟩,⟨9,false,75,2498⟩,⟨7,true,81,2923⟩,⟨4,true,31,3086⟩,⟨1,false,26,6320⟩,⟨5,false,75,6968⟩]⟩
def fork107 : Record := ⟨false,false,false,false,[false,false,false,false,false,false,false,false,false,false],16,[⟨10,false,72,1908⟩,⟨10,true,81,1904⟩,⟨10,false,74,2492⟩,⟨9,true,81,2492⟩,⟨8,false,36,2458⟩,⟨8,true,36,2596⟩,⟨10,false,90,3034⟩,⟨8,true,81,3388⟩,⟨7,false,36,2280⟩,⟨7,true,81,3546⟩,⟨7,false,72,4176⟩,⟨7,false,74,4718⟩,⟨6,true,81,4106⟩,⟨7,false,90,5260⟩,⟨5,true,81,4848⟩,⟨6,false,91,6911⟩,⟨2,false,91,9449⟩,⟨0,true,82,9497⟩,⟨1,false,75,8434⟩,⟨3,false,91,8707⟩,⟨1,true,82,8755⟩,⟨0,true,81,9318⟩,⟨0,false,72,9258⟩,⟨2,false,75,7692⟩,⟨4,false,91,7965⟩,⟨2,true,82,8013⟩,⟨1,true,81,8432⟩,⟨0,true,36,8408⟩,⟨1,false,72,8516⟩,⟨3,false,75,8452⟩,⟨5,false,91,7223⟩,⟨3,true,82,7271⟩,⟨2,true,81,7690⟩,⟨1,true,36,7666⟩,⟨3,false,74,7718⟩,⟨4,false,75,7710⟩,⟨0,true,66,8158⟩,⟨4,true,82,6529⟩,⟨3,false,72,7162⟩,⟨3,false,42,7048⟩,⟨0,false,171,8502⟩,⟨2,false,72,7774⟩,⟨5,false,75,5466⟩,⟨3,true,81,6914⟩,⟨0,true,31,6054⟩,⟨1,true,66,7416⟩,⟨7,false,91,5739⟩,⟨5,true,82,5787⟩,⟨4,false,72,6386⟩,⟨4,false,42,6306⟩,⟨6,false,75,4724⟩,⟨4,true,81,5742⟩,⟨1,true,31,5312⟩,⟨3,false,36,6347⟩,⟨2,true,66,6674⟩,⟨8,false,91,4997⟩,⟨6,true,82,5045⟩,⟨6,false,74,5495⟩,⟨4,false,36,5605⟩,⟨5,false,72,5548⟩,⟨4,false,74,6546⟩,⟨0,true,64,6986⟩,⟨7,false,75,3982⟩,⟨2,true,31,4570⟩,⟨9,false,91,4255⟩,⟨7,true,82,4303⟩,⟨6,false,72,4902⟩,⟨6,false,42,4863⟩,⟨5,false,74,5804⟩,⟨1,true,64,6244⟩,⟨8,false,75,3240⟩,⟨3,true,31,3828⟩,⟨0,false,26,7062⟩]⟩
def fork108 : Record := ⟨false,false,false,false,[false,false,false,false,false,false,false,false,false,false,false,false],17,[⟨12,false,90,1039⟩,⟨10,false,72,1860⟩,⟨10,true,81,1844⟩,⟨9,false,36,1716⟩,⟨9,true,36,1804⟩,⟨9,false,72,2650⟩,⟨9,true,81,2646⟩,⟨9,false,74,3234⟩,⟨8,true,81,3234⟩,⟨7,false,36,3200⟩,⟨7,true,36,3338⟩,⟨9,false,90,3776⟩,⟨7,true,81,4130⟩,⟨6,false,36,3022⟩,⟨6,true,81,4288⟩,⟨6,false,72,4918⟩,⟨6,false,74,5460⟩,⟨5,true,81,4848⟩,⟨6,false,90,6002⟩,⟨4,true,81,5742⟩,⟨5,false,91,7653⟩,⟨1,false,91,10191⟩,⟨0,false,75,9176⟩,⟨2,false,91,9449⟩,⟨0,true,82,9497⟩,⟨1,false,75,8434⟩,⟨3,false,91,8707⟩,⟨1,true,82,8755⟩,⟨0,true,81,9174⟩,⟨0,false,72,9258⟩,⟨2,false,75,9194⟩,⟨4,false,91,7965⟩,⟨2,true,82,8013⟩,⟨1,true,81,8432⟩,⟨0,true,36,8408⟩,⟨2,false,74,8460⟩,⟨3,false,75,8452⟩,⟨3,true,82,7271⟩,⟨2,false,72,7904⟩,⟨2,false,42,7790⟩,⟨1,false,72,8516⟩,⟨4,false,75,7710⟩,⟨2,true,81,7656⟩,⟨0,true,66,8158⟩,⟨6,false,91,6481⟩,⟨4,true,82,6529⟩,⟨3,false,72,7162⟩,⟨3,false,42,7048⟩,⟨5,false,75,5466⟩,⟨3,true,81,6484⟩,⟨0,true,31,6054⟩,⟨2,false,36,7089⟩,⟨1,true,66,7416⟩,⟨7,false,91,5739⟩,⟨5,true,82,5787⟩,⟨5,false,74,6237⟩,⟨3,false,36,6347⟩,⟨4,false,72,6290⟩,⟨3,false,74,7288⟩,⟨6,false,75,4724⟩,⟨1,true,31,5312⟩,⟨8,false,91,4997⟩,⟨6,true,82,5045⟩,⟨5,false,72,5644⟩,⟨5,false,42,5605⟩,⟨4,false,74,6546⟩,⟨0,true,64,6986⟩,⟨7,false,75,3982⟩,⟨2,true,31,4570⟩,⟨9,false,91,4255⟩,⟨7,true,82,4303⟩,⟨6,false,42,4863⟩,⟨1,true,64,6244⟩,⟨8,false,75,3240⟩,⟨3,true,31,3828⟩,⟨0,false,26,7062⟩]⟩
def fork109 : Record := ⟨true,true,true,false,[false,false,false,false,false,true,false,true,false],1,[⟨9,false,36,2028⟩]⟩
def fork110 : Record := ⟨false,true,true,true,[false,false,false,false,false,true,false,true],2,[⟨8,false,36,2770⟩,⟨6,true,31,3382⟩]⟩
def fork111 : Record := ⟨true,false,true,true,[false,false,false,false,false,false,false,false,true,false],3,[⟨10,false,42,2138⟩,⟨7,false,36,3082⟩,⟨5,true,31,3694⟩]⟩
def fork112 : Record := ⟨false,true,false,true,[false,false,false,false,false,false,false,false,false,true],4,[⟨10,false,74,2524⟩,⟨9,false,72,2979⟩,⟨9,false,42,2880⟩,⟨6,false,36,3824⟩,⟨4,true,31,4436⟩]⟩
def fork113 : Record := ⟨true,false,true,false,[false,false,false,false,false,false,false,false,false,false],5,[⟨10,false,72,1811⟩,⟨9,false,74,2836⟩,⟨8,false,72,3291⟩,⟨8,false,42,3192⟩,⟨5,false,36,4136⟩,⟨3,true,31,4748⟩]⟩
def fork114 : Record := ⟨true,true,true,true,[false,false,false,false,false,false,true,false,true],2,[⟨8,true,66,2222⟩,⟨8,false,171,2530⟩,⟨9,false,72,3236⟩]⟩
def fork115 : Record := ⟨true,true,true,true,[false,false,false,false,false,false,false,true,false],3,[⟨7,true,64,2222⟩,⟨9,false,72,2530⟩,⟨7,true,66,2724⟩,⟨7,false,171,3032⟩,⟨8,false,72,3738⟩]⟩
def fork116 : Record := ⟨false,true,true,true,[false,false,false,false,false,false,false,false,true],4,[⟨9,true,81,2462⟩,⟨9,false,72,2770⟩,⟨6,true,64,2964⟩,⟨8,false,72,3272⟩,⟨6,true,66,3466⟩,⟨6,false,171,3774⟩,⟨7,false,72,4480⟩]⟩
def fork117 : Record := ⟨true,false,true,true,[false,false,false,false,false,false,false,false,false,false],5,[⟨10,true,81,1905⟩,⟨8,true,81,2774⟩,⟨8,false,72,3082⟩,⟨5,true,64,3276⟩,⟨7,false,72,3584⟩,⟨5,true,66,3778⟩,⟨5,false,171,4086⟩,⟨6,false,72,4792⟩]⟩
def fork118 : Record := ⟨false,true,false,true,[false,false,false,false,false,false,false,false,false],6,[⟨9,false,72,2553⟩,⟨8,false,74,3578⟩,⟨7,false,72,4033⟩,⟨7,false,42,3934⟩,⟨4,false,36,4878⟩,⟨2,true,31,5490⟩,⟨9,true,81,2647⟩,⟨7,true,81,3516⟩,⟨4,true,64,4018⟩,⟨6,false,72,4326⟩,⟨4,true,66,4520⟩,⟨4,false,171,4828⟩,⟨5,false,72,5534⟩]⟩
def fork119 : Record := ⟨false,false,true,false,[false,false,false,false,false,false,false,false,false,false,false],7,[⟨11,false,91,2771⟩,⟨9,true,82,2819⟩,⟨8,true,81,3389⟩,⟨7,true,36,3214⟩,⟨8,false,72,3295⟩,⟨7,false,74,4320⟩,⟨6,false,72,4775⟩,⟨6,false,42,4676⟩,⟨3,false,36,5620⟩,⟨1,true,31,6232⟩,⟨6,true,81,4258⟩,⟨3,true,64,4760⟩,⟨5,false,72,5068⟩,⟨3,true,66,5262⟩,⟨3,false,171,5570⟩,⟨4,false,72,6276⟩]⟩
def fork120 : Record := ⟨true,true,true,true,[false,false,false,false,false,false,false,false,true,true,true],2,[⟨9,false,41,2588⟩,⟨11,false,75,3236⟩]⟩
def fork121 : Record := ⟨true,true,true,true,[false,false,false,false,false,false,false,false,true,true],3,[⟨7,true,64,2222⟩,⟨9,false,72,2530⟩,⟨8,false,41,3090⟩,⟨10,false,75,3738⟩]⟩
def fork122 : Record := ⟨true,true,true,true,[false,false,false,false,false,false,false,false,true],4,[⟨9,false,72,2530⟩,⟨6,true,64,2724⟩,⟨8,false,72,3032⟩,⟨7,false,41,3592⟩,⟨9,false,75,4240⟩]⟩
def fork123 : Record := ⟨true,true,true,true,[false,false,false,false,false,false,false,false,false],5,[⟨9,false,72,2530⟩,⟨8,false,72,3032⟩,⟨5,true,64,3226⟩,⟨7,false,72,3534⟩,⟨6,false,41,4094⟩,⟨8,false,75,4742⟩]⟩
def fork124 : Record := ⟨false,true,true,true,[false,false,false,false,false,false,false,false],6,[⟨8,false,36,2637⟩,⟨8,false,72,3272⟩,⟨7,false,72,3774⟩,⟨4,true,64,3968⟩,⟨6,false,72,4276⟩,⟨5,false,41,4836⟩,⟨7,false,75,5484⟩]⟩
def fork125 : Record := ⟨false,false,true,true,[false,false,false,false,false,false,false,false,false,false],7,[⟨10,false,75,1756⟩,⟨8,true,81,2181⟩,⟨5,true,31,2344⟩,⟨7,false,36,3379⟩,⟨7,false,72,4014⟩,⟨6,false,72,4516⟩,⟨3,true,64,4710⟩,⟨5,false,72,5018⟩,⟨4,false,41,5578⟩,⟨6,false,75,6226⟩]⟩
def fork126 : Record := ⟨false,false,false,true,[false,false,false,false,false,false,false,false,false,false],8,[⟨10,false,91,3513⟩,⟨8,true,82,3561⟩,⟨7,true,81,4131⟩,⟨6,true,36,3956⟩,⟨7,false,72,4037⟩,⟨6,false,74,5062⟩,⟨5,false,72,5517⟩,⟨5,false,42,5418⟩,⟨2,false,36,6362⟩,⟨0,true,31,6974⟩,⟨5,true,81,5000⟩,⟨2,true,64,5502⟩,⟨4,false,72,5810⟩,⟨2,true,66,6004⟩,⟨2,false,171,6312⟩,⟨3,false,72,7018⟩,⟨9,false,75,2498⟩,⟨4,true,31,3086⟩,⟨6,false,36,4121⟩,⟨6,false,72,4756⟩,⟨3,false,41,6320⟩,⟨5,false,75,6968⟩]⟩
def fork127 : Record := ⟨false,false,false,false,[false,false,false,false,false,false,false,false,false,false,false,false,false],18,[⟨13,true,92,1400⟩,⟨12,false,90,1039⟩,⟨10,false,72,1750⟩,⟨9,false,36,1716⟩,⟨9,true,36,1804⟩,⟨11,false,90,1781⟩,⟨9,false,72,2602⟩,⟨9,true,81,2586⟩,⟨8,false,36,2458⟩,⟨8,true,36,2546⟩,⟨8,false,72,3392⟩,⟨8,true,81,3388⟩,⟨8,false,74,3976⟩,⟨7,true,81,3976⟩,⟨6,false,36,3942⟩,⟨6,true,36,4080⟩,⟨8,false,90,4518⟩,⟨6,true,81,4873⟩,⟨5,false,36,4863⟩,⟨5,true,81,5030⟩,⟨5,false,72,5660⟩,⟨5,false,74,6202⟩,⟨4,true,81,5742⟩,⟨5,false,90,6744⟩,⟨3,true,81,6484⟩,⟨4,false,91,8395⟩,⟨0,false,91,10933⟩,⟨1,false,91,10191⟩,⟨0,false,75,9176⟩,⟨2,false,91,9449⟩,⟨0,true,82,9497⟩,⟨1,false,75,9936⟩,⟨3,false,91,8707⟩,⟨1,true,82,8755⟩,⟨0,true,81,9174⟩,⟨1,false,74,9202⟩,⟨2,false,75,9194⟩,⟨2,true,82,8013⟩,⟨1,false,72,8646⟩,⟨1,false,42,8532⟩,⟨0,false,72,9258⟩,⟨3,false,75,8452⟩,⟨1,true,81,8398⟩,⟨5,false,91,7223⟩,⟨3,true,82,7271⟩,⟨2,false,72,7904⟩,⟨2,false,42,7790⟩,⟨4,false,75,7710⟩,⟨2,true,81,7226⟩,⟨1,false,36,7831⟩,⟨0,true,66,8158⟩,⟨6,false,91,6481⟩,⟨4,true,82,6529⟩,⟨4,false,74,6979⟩,⟨2,false,36,7089⟩,⟨3,false,72,7032⟩,⟨2,false,74,8030⟩,⟨5,false,75,5466⟩,⟨0,true,31,6054⟩,⟨7,false,91,5739⟩,⟨5,true,82,5787⟩,⟨4,false,72,6386⟩,⟨4,false,42,6347⟩,⟨3,false,74,7288⟩,⟨6,false,75,4724⟩,⟨1,true,31,5312⟩,⟨8,false,91,4997⟩,⟨6,true,82,5045⟩,⟨5,false,42,5605⟩,⟨0,true,64,6986⟩,⟨7,false,75,3982⟩,⟨2,true,31,4570⟩,⟨9,false,91,4255⟩,⟨7,true,82,4303⟩,⟨5,true,36,4698⟩,⟨6,false,72,4779⟩,⟨1,true,64,6244⟩,⟨1,true,66,6746⟩,⟨1,false,171,7054⟩,⟨8,false,75,3240⟩,⟨3,true,31,3828⟩,⟨2,false,41,7062⟩]⟩

def items : List (Record × Record × Record) := [
  (fork0,leaf135,leaf15),
  (fork1,leaf23,leaf27),
  (fork2,fork0,fork1),
  (fork3,leaf38,leaf47),
  (fork4,leaf55,leaf62),
  (fork5,fork3,fork4),
  (fork6,leaf166,fork5),
  (fork7,leaf103,leaf236),
  (fork8,leaf103,leaf236),
  (fork9,leaf103,leaf236),
  (fork10,leaf112,leaf123),
  (fork11,fork9,fork10),
  (fork12,fork8,fork11),
  (fork13,fork7,fork12),
  (fork14,leaf55,fork13),
  (fork15,fork6,fork14),
  (fork16,fork2,fork15),
  (fork17,leaf199,leaf207),
  (fork18,leaf86,leaf91),
  (fork19,fork17,fork18),
  (fork20,leaf214,leaf223),
  (fork21,leaf103,fork20),
  (fork22,leaf103,leaf236),
  (fork23,leaf231,leaf236),
  (fork24,leaf103,leaf236),
  (fork25,leaf103,leaf236),
  (fork26,leaf112,leaf123),
  (fork27,fork25,fork26),
  (fork28,fork24,fork27),
  (fork29,fork23,fork28),
  (fork30,fork22,fork29),
  (fork31,fork21,fork30),
  (fork32,fork19,fork31),
  (fork33,fork16,fork32),
  (fork34,leaf135,fork33),
  (fork35,leaf231,leaf236),
  (fork36,fork35,fork13),
  (fork37,fork6,fork36),
  (fork38,fork2,fork37),
  (fork39,fork38,fork32),
  (fork40,fork34,fork39),
  (fork41,fork40,fork39),
  (fork42,leaf167,leaf174),
  (fork43,fork42,fork4),
  (fork44,leaf167,fork43),
  (fork45,fork44,fork36),
  (fork46,fork2,fork45),
  (fork47,fork46,fork32),
  (fork48,fork41,fork47),
  (fork49,leaf151,leaf159),
  (fork50,fork0,fork49),
  (fork51,leaf112,leaf123),
  (fork52,leaf240,fork51),
  (fork53,leaf55,fork52),
  (fork54,fork42,fork53),
  (fork55,leaf166,fork54),
  (fork56,fork55,fork36),
  (fork57,fork50,fork56),
  (fork58,fork57,fork32),
  (fork59,fork48,fork58),
  (fork60,leaf167,leaf174),
  (fork61,leaf51,leaf62),
  (fork62,fork60,fork61),
  (fork63,leaf166,fork62),
  (fork64,leaf240,leaf250),
  (fork65,leaf240,fork64),
  (fork66,fork8,fork65),
  (fork67,fork7,fork66),
  (fork68,fork35,fork67),
  (fork69,fork63,fork68),
  (fork70,fork50,fork69),
  (fork71,leaf231,fork20),
  (fork72,fork71,fork30),
  (fork73,fork19,fork72),
  (fork74,fork70,fork73),
  (fork75,fork59,fork74),
  (fork76,leaf151,leaf159),
  (fork77,fork0,fork76),
  (fork78,fork60,fork53),
  (fork79,leaf166,fork78),
  (fork80,fork79,fork68),
  (fork81,fork77,fork80),
  (fork82,leaf231,leaf236),
  (fork83,leaf240,leaf250),
  (fork84,leaf240,fork83),
  (fork85,fork24,fork84),
  (fork86,fork23,fork85),
  (fork87,fork82,fork86),
  (fork88,fork71,fork87),
  (fork89,fork19,fork88),
  (fork90,fork81,fork89),
  (fork91,fork75,fork90),
  (fork92,leaf240,fork51),
  (fork93,leaf181,fork92),
  (fork94,fork60,fork93),
  (fork95,leaf166,fork94),
  (fork96,leaf240,leaf250),
  (fork97,leaf240,fork96),
  (fork98,fork8,fork97),
  (fork99,fork7,fork98),
  (fork100,fork35,fork99),
  (fork101,fork95,fork100),
  (fork102,fork50,fork101),
  (fork103,leaf231,fork20),
  (fork104,fork103,fork87),
  (fork105,fork19,fork104),
  (fork106,fork102,fork105),
  (fork107,fork91,fork106),
  (fork108,fork107,fork106),
  (fork109,leaf231,leaf236),
  (fork110,fork109,fork51),
  (fork111,leaf181,fork110),
  (fork112,fork60,fork111),
  (fork113,leaf166,fork112),
  (fork114,fork9,fork96),
  (fork115,fork8,fork114),
  (fork116,fork7,fork115),
  (fork117,leaf55,fork116),
  (fork118,fork113,fork117),
  (fork119,fork2,fork118),
  (fork120,leaf240,fork83),
  (fork121,fork24,fork120),
  (fork122,fork23,fork121),
  (fork123,fork82,fork122),
  (fork124,fork71,fork123),
  (fork125,fork19,fork124),
  (fork126,fork119,fork125),
  (fork127,fork108,fork126)]

theorem checked : items.all (fun e => Record.check Data.side e.1 e.2.1 e.2.2) = true := by
  decide +kernel

theorem verified (r s u : Record) (a : (r,s,u) ∈ items) :
    Record.Leads Data.side r false s ∧ Record.Leads Data.side r true u :=
  Record.both Data.book (List.all_eq_true.mp checked _ a)

end HP3D.Profile.Runs.Strip.Detour.Library.Burst.Sample
