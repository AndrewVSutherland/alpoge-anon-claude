module
public import P.Framework.PointHyperplaneModels.SL2Representations.SubSubSubCancelRightSumSubDistrib
public import P.Framework.PointHyperplaneModels.SL2Representations.RangeCoeff

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.OnePointInftyTheory

section General
variable {k : Type} [Field k] [DecidableEq k]

theorem onePointIdentity_47 (γ : GL (Fin 2) k) {N : Finset (OnePoint k)} (hN : ∀ v ∈ N, γ • v ∈ N)
    (hγ : ∀ v ∈ N, γ • γ • v = v) {a : ℕ} (ha : Even a) {f g : k[X]} (h : IsCoprime f g)
    (hpos : 0 < matrixIdentityOnePoint (fun _ => a) N f g) (s : OnePoint k) : γ • onePoint_4 f g (γ • s) = onePoint_4 f g s := by
  obtain ⟨hB, gBImpl, powBoundInProof_77⟩ := isCoprimeEqRangeCoeff γ (fun _ => a) N id (γ • ·) h
  obtain ⟨hF, equivFinInProof, zMod_25⟩ := isCoprimeEqAdd γ (fun _ => a) N id (γ • ·) hB
  have back : stepBoundOnePoint (fun _ => a) N (fun v => γ • id v) (γ • ·) f g = matrixIdentityOnePoint (fun _ => a) N f g := by
    unfold matrixIdentityOnePoint stepBoundOnePoint
    congr 1
    exact Finset.sum_nbij' (γ • ·) (γ • ·) hN hN hγ hγ fun _ _ => rfl
  have key : ∀ {F G : k[X]}, stepBoundOnePoint (fun _ => a) N id (fun v => γ • γ • v) F G = matrixIdentityOnePoint (fun _ => a) N F G :=
    fun {F G} => by
      unfold matrixIdentityOnePoint stepBoundOnePoint
      congr 1
      exact Finset.sum_congr rfl fun v hvImpl => by simp only [id, hγ v hvImpl]
  have pos := hpos
  rw [← back, ← gBImpl, ← equivFinInProof, key] at pos
  rw [congrFun (mulCommIsUnitIffEq h hF (mulIdentity_183 (fun _ => ha) h hF hpos pos)) s, zMod_25, powBoundInProof_77]

def matrixGt_2 (h2 : (2 : k) ≠ 0) : GL (Fin 2) k :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![4, -12; 1, -4] (by
    rw [Matrix.det_fin_two_of]
    intro h
    exact h2 (mul_self_eq_zero.1 (by linear_combination -h)))

omit [DecidableEq k] in
private theorem matrixGtIdentity_13 (h2 : (2 : k) ≠ 0) : (matrixGt_2 h2 : Matrix (Fin 2) (Fin 2) k) = !![4, -12; 1, -4] :=
  rfl

theorem matrixGtEqT (h2 : (2 : k) ≠ 0) {s t : k} (hs : s ≠ 4) (e : 4 * s - 12 = t * (s - 4)) :
    matrixGt_2 h2 • (s : OnePoint k) = t := by
  have hs' : s + -4 ≠ 0 := by rwa [← sub_eq_add_neg, sub_ne_zero]
  simp [OnePoint.smul_some_eq_ite, matrixGtIdentity_13, hs']
  rw [div_eq_iff hs']
  linear_combination e

theorem sIdentity_53 (h2 : (2 : k) ≠ 0) {s : OnePoint k} (hs : matrixGt_2 h2 • s = s) :
    s = (6 : k) ∨ s = (2 : k) := by
  induction s using OnePoint.rec with
  | infty => simp [matrixGtIdentity_13, OnePoint.smul_infty_eq_ite] at hs
  | coe x =>
    have hx : x + -4 ≠ 0 := fun hx => by simp [matrixGtIdentity_13, OnePoint.smul_some_eq_ite, hx] at hs
    simp [matrixGtIdentity_13, OnePoint.smul_some_eq_ite, hx] at hs
    have e := (div_eq_iff hx).1 hs
    have : (x - 6) * (x - 2) = 0 := by linear_combination -e
    rcases mul_eq_zero.1 this with h | h
    · exact .inl (by rw [sub_eq_zero.1 h])
    · exact .inr (by rw [sub_eq_zero.1 h])

theorem matrixGtIdentity_2 (h2 : (2 : k) ≠ 0) : matrixGt_2 h2 • ((0 : k) : OnePoint k) = (3 : k) :=
  matrixGtEqT h2 (fun h => h2 (mul_self_eq_zero.1 (by linear_combination -h))) (by ring)

theorem matrixGtIdentity_9 (h2 : (2 : k) ≠ 0) : matrixGt_2 h2 • ((3 : k) : OnePoint k) = (0 : k) :=
  matrixGtEqT h2 (fun h => h2 (by linear_combination -2 * h)) (by ring)

theorem matrixGtIdentity_5 (h2 : (2 : k) ≠ 0) : matrixGt_2 h2 • ((2 : k) : OnePoint k) = (2 : k) :=
  matrixGtEqT h2 (fun h => h2 (by linear_combination -h)) (by ring)

theorem matrixGtIdentity_4 (h2 : (2 : k) ≠ 0) : matrixGt_2 h2 • ((6 : k) : OnePoint k) = (6 : k) :=
  matrixGtEqT h2 (fun h => h2 (by linear_combination h)) (by ring)
end General

variable {p : ℕ} [Fact p.Prime]

theorem zModIff_10 {v : OnePoint (ZMod p)} :
    v ∈ onePointZMod_5 p ↔ v = (0 : ZMod p) ∨ v = (2 : ZMod p) ∨ v = (3 : ZMod p) := by
  show v ∈ ({0, 2, 3} : Finset (ZMod p)).map ⟨(↑), OnePoint.coe_injective⟩ ↔ _
  simp only [Finset.mem_map, Finset.mem_insert, Finset.mem_singleton, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rcases hx with rfl | rfl | rfl <;> simp
  · rintro (rfl | rfl | rfl) <;> exact ⟨_, by simp, rfl⟩

theorem zModNeZero_19 (hp : 7 ≤ p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  have := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff 2 p).1 h')
  omega

theorem zModIdentity_83 (hp : 7 ≤ p) {a : ℕ} (ha : Even a) {f g : (ZMod p)[X]} (h : IsCoprime f g)
    (hpos : 0 < matrixIdentityOnePoint (fun _ => a) (onePointZMod_5 p) f g) :
    onePoint_4 f g ((6 : ZMod p) : OnePoint _) = (6 : ZMod p) ∨
      onePoint_4 f g ((6 : ZMod p) : OnePoint _) = (2 : ZMod p) := by
  have h2 := zModNeZero_19 hp
  have hN : ∀ v ∈ onePointZMod_5 p, matrixGt_2 h2 • v ∈ onePointZMod_5 p ∧ matrixGt_2 h2 • matrixGt_2 h2 • v = v := fun v hvImpl => by
    rcases zModIff_10.1 hvImpl with rfl | rfl | rfl <;>
      simp [zModIff_10, matrixGtIdentity_2, matrixGtIdentity_5, matrixGtIdentity_9]
  refine sIdentity_53 h2 ?_
  have := onePointIdentity_47 (matrixGt_2 h2) (fun v hvImpl => (hN v hvImpl).1) (fun v hvImpl => (hN v hvImpl).2) ha h hpos (6 : ZMod p)
  rwa [matrixGtIdentity_4] at this

end ArithmeticProofFramework.ResidueGeometry.OnePointInftyTheory
