import Growth
namespace Multiply.Binary
def X3 : W := [1,0,1,0]
def A3 : W := [1,0,1,0,1,0,1,1,1,1,0,1,0,0,0]
def Y3 : W := [1,0,0,0,0,1,1,0,1,1,0,1,1,1,0,1,1,0,0,0]
def B3 : W := [0,1,0,0,0,0,0,0,1,0,1,1,0,1,0,1,1,0,1,0,1,1,1,1,1,0,0]

theorem good3 (n : Nat) :
    robust T 0 (word X3 A3 Y3 B3 n) (3+2*n) :=
  family X3 A3 Y3 B3 3 (by native_decide) n
#print axioms good3
end Multiply.Binary
