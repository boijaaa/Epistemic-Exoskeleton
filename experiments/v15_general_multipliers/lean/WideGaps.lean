import WideSeries
import Parity

/-! The gap between the upper bound of §7 and the lower bound of §1.
    Each CSV row represents infinitely many bases of each parity. -/
namespace Wide
open Multiplication Parity

def gaps : Nat → Nat × Nat
  | 9 => (0,0)
  | 10 => (0,1)
  | 11 => (1,3)
  | 12 => (2,5)
  | 13 => (4,8)
  | 14 => (6,11)
  | 15 => (9,15)
  | 16 => (12,19)
  | 17 => (15,24)
  | 18 => (19,28)
  | 19 => (23,34)
  | 20 => (28,39)
  | 21 => (33,46)
  | 22 => (39,52)
  | 23 => (45,60)
  | 24 => (52,67)
  | 25 => (59,76)
  | 26 => (67,84)
  | 27 => (75,94)
  | 28 => (84,103)
  | 29 => (93,114)
  | 30 => (103,124)
  | 31 => (113,136)
  | 32 => (124,147)
  | 33 => (135,159)
  | 34 => (146,171)
  | 35 => (158,184)
  | 36 => (170,197)
  | 37 => (183,211)
  | 38 => (196,225)
  | 39 => (210,240)
  | 40 => (224,255)
  | _ => (0,0)

def extra (b m : Nat) := if b%2=0 then (gaps m).2 else (gaps m).1

set_option maxHeartbeats 6000000 in
theorem difference {b m : Nat} (hm : 9 ≤ m) (cap : m ≤ 40) (hb : m < b) :
    lower b m (Parity.index m) + extra b m = upper b m := by
  have casesM : m=9 ∨ m=10 ∨ m=11 ∨ m=12 ∨ m=13 ∨ m=14 ∨ m=15 ∨ m=16 ∨ m=17 ∨ m=18 ∨ m=19 ∨ m=20 ∨ m=21 ∨ m=22 ∨ m=23 ∨ m=24 ∨ m=25 ∨ m=26 ∨ m=27 ∨ m=28 ∨ m=29 ∨ m=30 ∨ m=31 ∨ m=32 ∨ m=33 ∨ m=34 ∨ m=35 ∨ m=36 ∨ m=37 ∨ m=38 ∨ m=39 ∨ m=40 := by omega
  rcases casesM with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    by_cases p : b%2=0
  · simp only [extra,upper,count,loss,if_pos p]
    change (1+2*9*b-(9*(11+(b-1-2)*4)/8))+0 = 1+2*9*b-(9*(b/2)+3-5)
    omega
  · simp only [extra,upper,count,loss,if_neg p]
    change (1+2*9*b-(9*(11+(b-1-2)*4)/8))+0 = 1+2*9*b-(9*(b/2)+3-0)
    omega
  · simp only [extra,upper,count,loss,if_pos p]
    change (1+2*10*b-(17+(b-1-3)*5))+1 = 1+2*10*b-(10*(b/2)+3-7)
    omega
  · simp only [extra,upper,count,loss,if_neg p]
    change (1+2*10*b-(17+(b-1-3)*5))+0 = 1+2*10*b-(10*(b/2)+3-1)
    omega
  · simp only [extra,upper,count,loss,if_pos p]
    change (1+2*11*b-(11*(17+(b-1-3)*5)/10))+3 = 1+2*11*b-(11*(b/2)+3-10)
    omega
  · simp only [extra,upper,count,loss,if_neg p]
    change (1+2*11*b-(11*(17+(b-1-3)*5)/10))+1 = 1+2*11*b-(11*(b/2)+3-2)
    omega
  · simp only [extra,upper,count,loss,if_pos p]
    change (1+2*12*b-(19+(b-1-3)*6))+5 = 1+2*12*b-(12*(b/2)+3-13)
    omega
  · simp only [extra,upper,count,loss,if_neg p]
    change (1+2*12*b-(19+(b-1-3)*6))+2 = 1+2*12*b-(12*(b/2)+3-4)
    omega
  · simp only [extra,upper,count,loss,if_pos p]
    change (1+2*13*b-(13*(19+(b-1-3)*6)/12))+8 = 1+2*13*b-(13*(b/2)+3-17)
    omega
  · simp only [extra,upper,count,loss,if_neg p]
    change (1+2*13*b-(13*(19+(b-1-3)*6)/12))+4 = 1+2*13*b-(13*(b/2)+3-6)
    omega
  · simp only [extra,upper,count,loss,if_pos p]
    change (1+2*14*b-(21+(b-1-3)*7))+11 = 1+2*14*b-(14*(b/2)+3-21)
    omega
  · simp only [extra,upper,count,loss,if_neg p]
    change (1+2*14*b-(21+(b-1-3)*7))+6 = 1+2*14*b-(14*(b/2)+3-9)
    omega
  · simp only [extra,upper,count,loss,if_pos p]
    change (1+2*15*b-(15*(21+(b-1-3)*7)/14))+15 = 1+2*15*b-(15*(b/2)+3-26)
    omega
  · simp only [extra,upper,count,loss,if_neg p]
    change (1+2*15*b-(15*(21+(b-1-3)*7)/14))+9 = 1+2*15*b-(15*(b/2)+3-12)
    omega
  · simp only [extra,upper,count,loss,if_pos p]
    change (1+2*16*b-(23+(b-1-3)*8))+19 = 1+2*16*b-(16*(b/2)+3-31)
    omega
  · simp only [extra,upper,count,loss,if_neg p]
    change (1+2*16*b-(23+(b-1-3)*8))+12 = 1+2*16*b-(16*(b/2)+3-16)
    omega
  · simp only [extra,upper,count,loss,if_pos p]
    change (1+2*17*b-(17*(23+(b-1-3)*8)/16))+24 = 1+2*17*b-(17*(b/2)+3-37)
    omega
  · simp only [extra,upper,count,loss,if_neg p]
    change (1+2*17*b-(17*(23+(b-1-3)*8)/16))+15 = 1+2*17*b-(17*(b/2)+3-20)
    omega
  · simp only [extra,upper,count,loss,if_pos p]
    change (1+2*18*b-(33+(b-1-4)*9))+28 = 1+2*18*b-(18*(b/2)+3-43)
    omega
  · simp only [extra,upper,count,loss,if_neg p]
    change (1+2*18*b-(33+(b-1-4)*9))+19 = 1+2*18*b-(18*(b/2)+3-25)
    omega
  · simp only [extra,upper,count,loss,if_pos p]
    change (1+2*19*b-(19*(33+(b-1-4)*9)/18))+34 = 1+2*19*b-(19*(b/2)+3-50)
    omega
  · simp only [extra,upper,count,loss,if_neg p]
    change (1+2*19*b-(19*(33+(b-1-4)*9)/18))+23 = 1+2*19*b-(19*(b/2)+3-30)
    omega
  · simp only [extra,upper,count,loss,if_pos p]
    change (1+2*20*b-(35+(b-1-4)*10))+39 = 1+2*20*b-(20*(b/2)+3-57)
    omega
  · simp only [extra,upper,count,loss,if_neg p]
    change (1+2*20*b-(35+(b-1-4)*10))+28 = 1+2*20*b-(20*(b/2)+3-36)
    omega
  · simp only [extra,upper,count,loss,if_pos p]
    change (1+2*21*b-(21*(35+(b-1-4)*10)/20))+46 = 1+2*21*b-(21*(b/2)+3-65)
    omega
  · simp only [extra,upper,count,loss,if_neg p]
    change (1+2*21*b-(21*(35+(b-1-4)*10)/20))+33 = 1+2*21*b-(21*(b/2)+3-42)
    omega
  · simp only [extra,upper,count,loss,if_pos p]
    change (1+2*22*b-(37+(b-1-4)*11))+52 = 1+2*22*b-(22*(b/2)+3-73)
    omega
  · simp only [extra,upper,count,loss,if_neg p]
    change (1+2*22*b-(37+(b-1-4)*11))+39 = 1+2*22*b-(22*(b/2)+3-49)
    omega
  · simp only [extra,upper,count,loss,if_pos p]
    change (1+2*23*b-(23*(37+(b-1-4)*11)/22))+60 = 1+2*23*b-(23*(b/2)+3-82)
    omega
  · simp only [extra,upper,count,loss,if_neg p]
    change (1+2*23*b-(23*(37+(b-1-4)*11)/22))+45 = 1+2*23*b-(23*(b/2)+3-56)
    omega
  · simp only [extra,upper,count,loss,if_pos p]
    change (1+2*24*b-(39+(b-1-4)*12))+67 = 1+2*24*b-(24*(b/2)+3-91)
    omega
  · simp only [extra,upper,count,loss,if_neg p]
    change (1+2*24*b-(39+(b-1-4)*12))+52 = 1+2*24*b-(24*(b/2)+3-64)
    omega
  · simp only [extra,upper,count,loss,if_pos p]
    change (1+2*25*b-(25*(39+(b-1-4)*12)/24))+76 = 1+2*25*b-(25*(b/2)+3-101)
    omega
  · simp only [extra,upper,count,loss,if_neg p]
    change (1+2*25*b-(25*(39+(b-1-4)*12)/24))+59 = 1+2*25*b-(25*(b/2)+3-72)
    omega
  · simp only [extra,upper,count,loss,if_pos p]
    change (1+2*26*b-(41+(b-1-4)*13))+84 = 1+2*26*b-(26*(b/2)+3-111)
    omega
  · simp only [extra,upper,count,loss,if_neg p]
    change (1+2*26*b-(41+(b-1-4)*13))+67 = 1+2*26*b-(26*(b/2)+3-81)
    omega
  · simp only [extra,upper,count,loss,if_pos p]
    change (1+2*27*b-(27*(41+(b-1-4)*13)/26))+94 = 1+2*27*b-(27*(b/2)+3-122)
    omega
  · simp only [extra,upper,count,loss,if_neg p]
    change (1+2*27*b-(27*(41+(b-1-4)*13)/26))+75 = 1+2*27*b-(27*(b/2)+3-90)
    omega
  · simp only [extra,upper,count,loss,if_pos p]
    change (1+2*28*b-(43+(b-1-4)*14))+103 = 1+2*28*b-(28*(b/2)+3-133)
    omega
  · simp only [extra,upper,count,loss,if_neg p]
    change (1+2*28*b-(43+(b-1-4)*14))+84 = 1+2*28*b-(28*(b/2)+3-100)
    omega
  · simp only [extra,upper,count,loss,if_pos p]
    change (1+2*29*b-(29*(43+(b-1-4)*14)/28))+114 = 1+2*29*b-(29*(b/2)+3-145)
    omega
  · simp only [extra,upper,count,loss,if_neg p]
    change (1+2*29*b-(29*(43+(b-1-4)*14)/28))+93 = 1+2*29*b-(29*(b/2)+3-110)
    omega
  · simp only [extra,upper,count,loss,if_pos p]
    change (1+2*30*b-(45+(b-1-4)*15))+124 = 1+2*30*b-(30*(b/2)+3-157)
    omega
  · simp only [extra,upper,count,loss,if_neg p]
    change (1+2*30*b-(45+(b-1-4)*15))+103 = 1+2*30*b-(30*(b/2)+3-121)
    omega
  · simp only [extra,upper,count,loss,if_pos p]
    change (1+2*31*b-(31*(45+(b-1-4)*15)/30))+136 = 1+2*31*b-(31*(b/2)+3-170)
    omega
  · simp only [extra,upper,count,loss,if_neg p]
    change (1+2*31*b-(31*(45+(b-1-4)*15)/30))+113 = 1+2*31*b-(31*(b/2)+3-132)
    omega
  · simp only [extra,upper,count,loss,if_pos p]
    change (1+2*32*b-(47+(b-1-4)*16))+147 = 1+2*32*b-(32*(b/2)+3-183)
    omega
  · simp only [extra,upper,count,loss,if_neg p]
    change (1+2*32*b-(47+(b-1-4)*16))+124 = 1+2*32*b-(32*(b/2)+3-144)
    omega
  · simp only [extra,upper,count,loss,if_pos p]
    change (1+2*33*b-(33*(47+(b-1-4)*16)/32))+159 = 1+2*33*b-(33*(b/2)+3-197)
    omega
  · simp only [extra,upper,count,loss,if_neg p]
    change (1+2*33*b-(33*(47+(b-1-4)*16)/32))+135 = 1+2*33*b-(33*(b/2)+3-156)
    omega
  · simp only [extra,upper,count,loss,if_pos p]
    change (1+2*34*b-(65+(b-1-5)*17))+171 = 1+2*34*b-(34*(b/2)+3-211)
    omega
  · simp only [extra,upper,count,loss,if_neg p]
    change (1+2*34*b-(65+(b-1-5)*17))+146 = 1+2*34*b-(34*(b/2)+3-169)
    omega
  · simp only [extra,upper,count,loss,if_pos p]
    change (1+2*35*b-(35*(65+(b-1-5)*17)/34))+184 = 1+2*35*b-(35*(b/2)+3-226)
    omega
  · simp only [extra,upper,count,loss,if_neg p]
    change (1+2*35*b-(35*(65+(b-1-5)*17)/34))+158 = 1+2*35*b-(35*(b/2)+3-182)
    omega
  · simp only [extra,upper,count,loss,if_pos p]
    change (1+2*36*b-(67+(b-1-5)*18))+197 = 1+2*36*b-(36*(b/2)+3-241)
    omega
  · simp only [extra,upper,count,loss,if_neg p]
    change (1+2*36*b-(67+(b-1-5)*18))+170 = 1+2*36*b-(36*(b/2)+3-196)
    omega
  · simp only [extra,upper,count,loss,if_pos p]
    change (1+2*37*b-(37*(67+(b-1-5)*18)/36))+211 = 1+2*37*b-(37*(b/2)+3-257)
    omega
  · simp only [extra,upper,count,loss,if_neg p]
    change (1+2*37*b-(37*(67+(b-1-5)*18)/36))+183 = 1+2*37*b-(37*(b/2)+3-210)
    omega
  · simp only [extra,upper,count,loss,if_pos p]
    change (1+2*38*b-(69+(b-1-5)*19))+225 = 1+2*38*b-(38*(b/2)+3-273)
    omega
  · simp only [extra,upper,count,loss,if_neg p]
    change (1+2*38*b-(69+(b-1-5)*19))+196 = 1+2*38*b-(38*(b/2)+3-225)
    omega
  · simp only [extra,upper,count,loss,if_pos p]
    change (1+2*39*b-(39*(69+(b-1-5)*19)/38))+240 = 1+2*39*b-(39*(b/2)+3-290)
    omega
  · simp only [extra,upper,count,loss,if_neg p]
    change (1+2*39*b-(39*(69+(b-1-5)*19)/38))+210 = 1+2*39*b-(39*(b/2)+3-240)
    omega
  · simp only [extra,upper,count,loss,if_pos p]
    change (1+2*40*b-(71+(b-1-5)*20))+255 = 1+2*40*b-(40*(b/2)+3-307)
    omega
  · simp only [extra,upper,count,loss,if_neg p]
    change (1+2*40*b-(71+(b-1-5)*20))+224 = 1+2*40*b-(40*(b/2)+3-256)
    omega

theorem within {b m : Nat} (hm : 9 ≤ m) (cap : m ≤ 40) (hb : m < b)
    (w : List (Fin b)) (hw : EnoughByAnswer (times b m (by omega) (by omega)) ⟨0,by omega⟩ w) :
    upper b m ≤ w.length + extra b m := by
  rw [←difference hm cap hb]
  exact Nat.add_le_add_right (best (by omega) (by omega) w hw).1 _

#print axioms difference
#print axioms within
end Wide
