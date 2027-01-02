import Growth
namespace Multiply.Binary
def X2 : W := [1,0,1,0]
def A2 : W := [1,0,1,0,1,1,0,1,0,1,0,1,1,1,1,1,1,0,1,0,0,0,0,0,0,0,1,0,1,0]
def Y2 : W := [1,0,0,0,0,1,1,0,1,1,0,1,1,1,0,1,1,0,0,0]
def B2 : W := []

theorem good2 (n : Nat) :
    robust T 0 (word X2 A2 Y2 B2 n) (2+2*n) :=
  family X2 A2 Y2 B2 2 (by native_decide) n
#print axioms good2
end Multiply.Binary
