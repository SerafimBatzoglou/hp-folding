module

public import HP3D.CompactJointPlane

/-! Identify the nine classes in each scan directly from the 58 principal slot products. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

namespace Joint

open Paired (payment items)
set_option maxHeartbeats 6500000

def source (z : ℕ → ℝ) (i : ℕ) (a b : ℝ) (k : ℕ) : ℝ :=
  let f := fun n => z (i+n)
  match k with
  | 0 => 3/4*(f 134+a*f 135)+1/2*(f 173+b*f 172)
  | 1 => 3/2*(f 147+a*(f 148+f 149+f 150)+b*f 167)+1/2*(f 181+b*f 67)
  | 2 => 1/2*(f 158+a*(f 159+f 160+f 161)+b*(f 167+f 169))
  | 3 => 3/4*(2*f 130+f 131+a*(2*f 132+f 133))+1/2*f 180
  | 4 => 3/4*(2*(f 136+f 173)+f 137+a*(f 138+f 140+f 142+2*(f 139+f 141))
      +b*(f 167+f 168+2*f 172))
  | 5 => 3/2*(f 143+a*(f 144+f 145+f 146)+b*f 168)
  | 6 => 3/2*(f 151+a*(f 152+f 153+f 154)+b*(f 167+f 168))+1/2*(f 181+b*f 67)
  | 7 => 1/2*(f 155+a*(f 156+f 157)+b*f 168)
  | _ => 1/2*(f 162+a*(f 163+f 164+f 165)+b*(f 166+f 167+f 168+f 169))

def nine (z : ℕ → ℝ) (j : ℕ) (f : ℕ → ℝ) :=
  z (j+124)*f 0 + z (j+126)*f 1 + z (j+128)*f 2 +
  z (j+124)*f 3 + z (j+125)*f 4 + z (j+126)*f 5 +
  z (j+127)*f 6 + z (j+128)*f 7 + z (j+129)*f 8

variable {z : ℕ → ℝ} {i j : ℕ} {a b : ℝ}

theorem grouped (d : Paired.Data z j) (i : ℕ) (a b L H : ℝ) :
    payment z i j a b L H items =
    nine z j (fun k => source z i a b k * (if k < 3 then L else H)) := by
  norm_num [nine,source,payment,items,Paired.Item.pay,Paired.Tag.factor,
    d.first,d.rightA,d.rightB]
  ring

theorem source_nonneg (p : ∀ k, 0 ≤ z k) (ha : 0 ≤ a) (hb : 0 ≤ b) (i k : ℕ) :
    0 ≤ source z i a b k := by
  have g := fun t => p (i+t)
  have z67 := g 67
  have z130 := g 130
  have z131 := g 131
  have z132 := g 132
  have z133 := g 133
  have z134 := g 134
  have z135 := g 135
  have z136 := g 136
  have z137 := g 137
  have z138 := g 138
  have z139 := g 139
  have z140 := g 140
  have z141 := g 141
  have z142 := g 142
  have z143 := g 143
  have z144 := g 144
  have z145 := g 145
  have z146 := g 146
  have z147 := g 147
  have z148 := g 148
  have z149 := g 149
  have z150 := g 150
  have z151 := g 151
  have z152 := g 152
  have z153 := g 153
  have z154 := g 154
  have z155 := g 155
  have z156 := g 156
  have z157 := g 157
  have z158 := g 158
  have z159 := g 159
  have z160 := g 160
  have z161 := g 161
  have z162 := g 162
  have z163 := g 163
  have z164 := g 164
  have z165 := g 165
  have z166 := g 166
  have z167 := g 167
  have z168 := g 168
  have z169 := g 169
  have z172 := g 172
  have z173 := g 173
  have z180 := g 180
  have z181 := g 181
  unfold source
  dsimp only
  split <;> positivity

theorem nine_le (p : ∀ k, 0 ≤ z k) (j : ℕ) {f g : ℕ → ℝ}
    (h : ∀ k < 9, f k ≤ g k) : nine z j f ≤ nine z j g := by
  unfold nine
  repeat' first | apply add_le_add | exact mul_le_mul_of_nonneg_left (h _ (by decide)) (p _)

end Joint

end
end HP3D.Profile.Compact
