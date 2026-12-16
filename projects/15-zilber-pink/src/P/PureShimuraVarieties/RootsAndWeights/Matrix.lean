import Mathlib

set_option autoImplicit false
namespace PureShimura.LT.R
open Matrix Finset

def logLeFinrank_2 : List (List ℤ) :=
  [[1,0,0,0,0,0,0],[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1],
   [1,0,1,0,0,0,0],[0,1,0,1,0,0,0],[0,0,1,1,0,0,0],[0,0,0,1,1,0,0],[0,0,0,0,1,1,0],[0,0,0,0,0,1,1],[1,0,1,1,0,0,0],
   [0,1,1,1,0,0,0],[0,1,0,1,1,0,0],[0,0,1,1,1,0,0],[0,0,0,1,1,1,0],[0,0,0,0,1,1,1],[1,1,1,1,0,0,0],[1,0,1,1,1,0,0],
   [0,1,1,1,1,0,0],[0,1,0,1,1,1,0],[0,0,1,1,1,1,0],[0,0,0,1,1,1,1],[1,1,1,1,1,0,0],[1,0,1,1,1,1,0],[0,1,1,2,1,0,0],
   [0,1,1,1,1,1,0],[0,1,0,1,1,1,1],[0,0,1,1,1,1,1],[1,1,1,2,1,0,0],[1,1,1,1,1,1,0],[1,0,1,1,1,1,1],[0,1,1,2,1,1,0],
   [0,1,1,1,1,1,1],[1,1,2,2,1,0,0],[1,1,1,2,1,1,0],[1,1,1,1,1,1,1],[0,1,1,2,2,1,0],[0,1,1,2,1,1,1],[1,1,2,2,1,1,0],
   [1,1,1,2,2,1,0],[1,1,1,2,1,1,1],[0,1,1,2,2,1,1],[1,1,2,2,2,1,0],[1,1,2,2,1,1,1],[1,1,1,2,2,1,1],[0,1,1,2,2,2,1],
   [1,1,2,3,2,1,0],[1,1,2,2,2,1,1],[1,1,1,2,2,2,1],[1,2,2,3,2,1,0],[1,1,2,3,2,1,1],[1,1,2,2,2,2,1],[1,2,2,3,2,1,1],
   [1,1,2,3,2,2,1],[1,2,2,3,2,2,1],[1,1,2,3,3,2,1],[1,2,2,3,3,2,1],[1,2,2,4,3,2,1],[1,2,3,4,3,2,1],[2,2,3,4,3,2,1]]
def pm (L : List (List ℤ)) : List (List ℤ) := L ++ L.map (·.map Neg.neg)
def aevalMemSubmodule_2 (n : ℕ) (l : List ℤ) : Fin n → ℤ := fun i => l.getD i 0
def vandermondeGtDet : List ℤ → List ℤ → ℤ
  | a :: l, b :: m => a * b + vandermondeGtDet l m
  | _, _ => 0
def expIdentity : ℕ → List (List ℤ)
  | 0 => [[]]
  | n + 1 => (expIdentity n).flatMap fun l => [-1 :: l, 0 :: l, 1 :: l]
theorem ofFnEqX {n : ℕ} (x : Fin n → ℤ) : aevalMemSubmodule_2 n (List.ofFn x) = x := funext fun i => by simp [aevalMemSubmodule_2]
theorem ofFnIdentity {n : ℕ} (l : List ℤ) (x : Fin n → ℤ) : vandermondeGtDet l (List.ofFn x) = aevalMemSubmodule_2 n l ⬝ᵥ x := by
  induction n generalizing l with
  | zero => cases l <;> rfl
  | succ n i => cases l <;> simp [vandermondeGtDet, aevalMemSubmodule_2, dotProduct, Fin.sum_univ_succ, i]
theorem ofFnMemExpIdentity {n : ℕ} (x : Fin n → ℤ) (h : ∀ i, -1 ≤ x i ∧ x i ≤ 1) : List.ofFn x ∈ expIdentity n := by
  induction n with
  | zero => simp [expIdentity]
  | succ n i =>
    refine List.mem_flatMap.2 ⟨_, i (fun j => x j.succ) fun j => h _, ?_⟩
    have := h 0
    simp only [List.ofFn_succ, List.mem_cons, List.cons.injEq, and_true]
    omega
structure MatrixInProof {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (L : List (List ℤ)) (g : ℤ) (d : ℕ) : Prop where
  nd : L.Nodup ∧ ∀ l ∈ L, List.ofFn (aevalMemSubmodule_2 n l) = l ∧ aevalMemSubmodule_2 n l ⬝ᵥ M *ᵥ aevalMemSubmodule_2 n l = 2
  one : ∀ i, List.ofFn (Pi.single i 1 : Fin n → ℤ) ∈ L
  ratFuncEqTop : ∀ l ∈ L, ∀ i, List.ofFn (aevalMemSubmodule_2 n l - Pi.single i ((aevalMemSubmodule_2 n l ᵥ* M) i)) ∈ L
  isKillingDistinct : ∀ i j, (L.map fun l => (aevalMemSubmodule_2 n l ᵥ* M) i * aevalMemSubmodule_2 n l j).sum = if i = j then g else 0
  min : ∀ x ∈ expIdentity n, (∀ l ∈ L, -1 ≤ vandermondeGtDet l x ∧ vandermondeGtDet l x ≤ 1) → x = List.replicate n 0 ∨ L.countP (vandermondeGtDet · x = 1) = d
def IsSymmMatrixCondition := pm logLeFinrank_2
def GrpOverDetCondition := pm ((logLeFinrank_2.filter (·.getD 6 0 = 0)).map (·.take 6))
theorem matrixIdentity_288 : MatrixInProof CartanMatrix.E₇ IsSymmMatrixCondition 36 27 ∧ IsSymmMatrixCondition.length = 126 :=
  ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel⟩
theorem matrixIdentity_390 : MatrixInProof CartanMatrix.E₆ GrpOverDetCondition 24 16 ∧ GrpOverDetCondition.length = 72 :=
  ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel⟩

def matrixInProof_3 (n : ℕ) : Matrix (Fin (n + 3)) (Fin (n + 3)) ℤ := of fun a => Pi.single ⟨min a (n + 1), by omega⟩ 1 +
  Pi.single ⟨min (a + 1) (n + 2), by omega⟩ (if a.1 = n + 2 then 1 else -1)
theorem cartanMatrixEqMatrix (n : ℕ) : CartanMatrix.D (n + 3) = matrixInProof_3 n * (matrixInProof_3 n)ᵀ ∧
    ∀ i j, (∃ v, v ᵥ* matrixInProof_3 n = Pi.single i 1 + Pi.single j 1) ∧ ∃ v, v ᵥ* matrixInProof_3 n = Pi.single i 1 - Pi.single j 1 := by
  let M := matrixInProof_3 n
  let Λ := LinearMap.range M.vecMulLinear
  have r : ∀ a, M a ∈ Λ := fun a => ⟨Pi.single a 1, single_one_vecMul a M⟩
  have s : ∀ i, Pi.single 0 1 - Pi.single i 1 ∈ Λ := fun i => by
    induction i using Fin.induction with
    | zero => simp
    | succ i h =>
      convert add_mem h (r i.castSucc) using 1
      ext j
      have := i.2
      simp only [M, matrixInProof_3, of_apply, Pi.add_apply, Pi.sub_apply, Pi.single_apply, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
      split_ifs <;> omega
  refine ⟨Matrix.ext fun a b => ?_, fun i j => ⟨(?_ : _ ∈ Λ), (?_ : _ ∈ Λ)⟩⟩
  · change _ = (_ + _) ⬝ᵥ M b
    simp only [M, matrixInProof_3, CartanMatrix.D, add_dotProduct, single_dotProduct, of_apply, Pi.add_apply, Pi.single_apply, Fin.ext_iff]
    split_ifs <;> omega
  · convert sub_mem (add_mem (r (Fin.last _)) (add_mem (s ⟨n + 1, by omega⟩) (s (Fin.last _)))) (add_mem (s i) (s j)) using 1
    rw [show M (Fin.last _) = Pi.single ⟨n + 1, by omega⟩ 1 + Pi.single (Fin.last _) 1 from funext fun j => by simp [M, matrixInProof_3, Fin.last]]
    abel
  convert sub_mem (s j) (s i) using 1
  abel

end PureShimura.LT.R
