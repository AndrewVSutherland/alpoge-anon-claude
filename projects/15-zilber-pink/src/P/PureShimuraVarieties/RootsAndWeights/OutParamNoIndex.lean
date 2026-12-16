import P.PureShimuraBounds.ZariskiClosureBounds.OfRealHomAddConj

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.K
open Finset AckLeAckLtAckRightTheory Matrix P
attribute [local irreducible] finrankEqSubmodule

structure Sc where
  F : ℕ → ℕ
  R : ℕ
  mono : Monotone F
  le : ∀ x, ContainsSpecialLinearImpl x → finrankEqSubmodule^[99] x ≤ F x
  factorialBound : ContainsSpecialLinearImpl R
def starIdentity_4 (m : ℕ) {R : ℕ} (b : ContainsSpecialLinearImpl R) : Sc := ⟨ack (m + 4), R, ack_mono_right _, fun _ b => (ackBound_7 (starIdentity b)).trans (ack_le_ack (by omega) le_rfl), b⟩
def sAImpl {R : ℕ} (b : ContainsSpecialLinearImpl R) : Sc := starIdentity_4 2 b
def monoMvPolynomial {F : ℕ → ℕ} (g : submoduleCompletion F) {R : ℕ} (b : ContainsSpecialLinearImpl R) : Sc := ⟨F, R, g.mono, fun x b => ((powBoundUnfold b).trans (rBound_3 8 _)).trans (g.le x), b⟩
namespace Sc
variable (s : Sc) {i j : ℕ}
def mvPolynomialInProof_3 (j : ℕ) : ℕ := s.F^[j] s.R
theorem succImpl (j : ℕ) : s.mvPolynomialInProof_3 (j + 1) = s.F (s.mvPolynomialInProof_3 j) := Function.iterate_succ_apply' _ _ _
theorem factorialBoundIdentity (j : ℕ) : ContainsSpecialLinearImpl (s.mvPolynomialInProof_3 j) := j.rec s.factorialBound fun j b => b.trans (((xLePow_2 _ _).trans (s.le _ b)).trans (s.succImpl j).ge)
theorem mulEqDiagonal (j : ℕ) (k : ℕ) (h : k ≤ 99 := by omega) : finrankEqSubmodule^[k] (s.mvPolynomialInProof_3 j) ≤ s.mvPolynomialInProof_3 (j + 1) :=
  (powBoundInProof_27 h _).trans ((s.le _ (s.factorialBoundIdentity j)).trans (s.succImpl j).ge)
theorem up (h : i ≤ j := by omega) : s.mvPolynomialInProof_3 i ≤ s.mvPolynomialInProof_3 j := monotone_nat_of_le_succ (s.mulEqDiagonal · 0) h
end Sc
theorem powBoundInProof_5 {F : ℕ → ℕ} (g : submoduleCompletion F) {j n : ℕ} (h : j ≤ 9 * n) (R : ℕ) : A j R ≤ F^[n] R :=
  (Function.monotone_iterate_of_id_le (fun x => (lt_ack_right 6 x).le) h R).trans ((congrFun (Function.iterate_mul _ 9 n) R).trans_le
    (g.mono.le_iterate_of_le g.le n R))

class mulIdentity (s : Sc) (n : ℕ) (j : outParam ℕ) : Prop where le : n ≤ s.mvPolynomialInProof_3 j
variable {s : Sc} {i j k l m n : ℕ} {K α β γ σ τ υ ι E : Type}
theorem subgroupEquivEval (s : Sc) (n k : ℕ) {j : ℕ} [h : mulIdentity s n j] (l : j ≤ k := by first | decide | omega) : n ≤ s.mvPolynomialInProof_3 k := h.le.trans (s.up l)
namespace mulIdentity
class NoIndexPriorityBleOutParamClass (b : Bool) : Prop where h : b = true
instance : NoIndexPriorityBleOutParamClass (no_index true) := ⟨rfl⟩
instance (priority := 10) mvPolynomialOfNat [h : NoIndexPriorityBleOutParamClass (Nat.ble n 65536)] : mulIdentity s (no_index (OfNat.ofNat n)) 0 := ⟨starIdentity s.factorialBound (Nat.le_of_ble_eq_true h.h)⟩
instance mvPolynomialInProof_3 : mulIdentity s (s.mvPolynomialInProof_3 j) j := ⟨le_rfl⟩
instance instMulIdentity_2 {R : ℕ} {b : ContainsSpecialLinearImpl R} : mulIdentity (sAImpl b) R 0 := ⟨le_rfl⟩
instance instMulIdentity_6 {F R} {g : submoduleCompletion F} {b : ContainsSpecialLinearImpl R} : mulIdentity (monoMvPolynomial g b) R 0 := ⟨le_rfl⟩
instance instMulIdentityStarIdentity {R : ℕ} {b : ContainsSpecialLinearImpl R} : mulIdentity (starIdentity_4 k b) R 0 := ⟨le_rfl⟩
section
variable [a : mulIdentity s m i] [b : mulIdentity s n j]
instance mul : mulIdentity s (m * n) (max i j + 1) := ⟨(mulLeMax (subgroupEquivEval s m _) (subgroupEquivEval s n _)).trans (s.mulEqDiagonal _ 1)⟩
instance add : mulIdentity s (m + n) (max i j + 1) := ⟨le_trans (by nlinarith [subgroupEquivEval s m (max i j), subgroupEquivEval s n (max i j)]) ((idealLeValuationBound _).trans (s.mulEqDiagonal _ 1))⟩
instance pow : mulIdentity s (m ^ n) (max i j + 1) := ⟨(derivIdealSheafIterate_pow_le ((subgroupEquivEval s m _).trans (Nat.le_add_right _ _)) ((subgroupEquivEval s n _).trans (Nat.le_add_right _ _))).trans
  (s.mulEqDiagonal _ 1)⟩
instance valuationBound : mulIdentity s (max m n) (max i j) := ⟨max_le (subgroupEquivEval s m _) (subgroupEquivEval s n _)⟩
omit b
instance cardEqAlgebraMap : mulIdentity s m.factorial (i + 1) := ⟨((Nat.factorial_le a.le).trans (isUnitFactorial _)).trans (s.mulEqDiagonal _ 1)⟩
instance intermediateFieldGt : mulIdentity s (m - n) i := ⟨(Nat.sub_le _ _).trans a.le⟩
instance evalLePow : mulIdentity s (m / n) i := ⟨(Nat.div_le_self _ _).trans a.le⟩
instance mulMemLinearMap : mulIdentity s (range m).card i := ⟨(card_range m).trans_le a.le⟩
instance val (x : Fin m) : mulIdentity s x.1 i := ⟨x.2.le.trans a.le⟩
theorem continuousAtGt {σ : Type} {u v : Fintype σ} (e : @Fintype.card σ v = m) : mulIdentity s (@Fintype.card σ u) i :=
  ⟨(Subsingleton.elim u v ▸ e :).trans_le a.le⟩
instance fin {_ : Fintype (Fin m)} : mulIdentity s (Fintype.card (Fin m)) i := continuousAtGt (Fintype.card_fin m)
end
instance mvPolynomialIdentity {_ : Fintype Unit} : mulIdentity s (Fintype.card Unit) 0 := continuousAtGt (a := ⟨starIdentity s.factorialBound⟩) Fintype.card_unit
instance empty {_ : Fintype Empty} : mulIdentity s (Fintype.card Empty) 0 := continuousAtGt (a := ⟨starIdentity s.factorialBound⟩) Fintype.card_empty
instance instMulIdentityCard_2 {_ : Fintype Bool} : mulIdentity s (Fintype.card Bool) 0 := continuousAtGt (a := ⟨starIdentity s.factorialBound⟩) Fintype.card_bool
section
variable [Fintype σ] [Fintype τ] [a : mulIdentity s (Fintype.card σ) i] [mulIdentity s (Fintype.card τ) j]
instance prodIdentity_2 {_ : Fintype (σ × τ)} : mulIdentity s (Fintype.card (σ × τ)) (max i j + 1) := continuousAtGt (Fintype.card_prod σ τ)
instance smImpl {_ : Fintype (σ ⊕ τ)} : mulIdentity s (Fintype.card (σ ⊕ τ)) (max i j + 1) := continuousAtGt (Fintype.card_sum (α := σ) (β := τ))
instance instMulIdentityCard {_ : Fintype (τ → σ)} : mulIdentity s (Fintype.card (τ → σ)) (max i j + 1) := by classical exact continuousAtGt Fintype.card_fun
instance opt {_ : Fintype (Option σ)} : mulIdentity s (Fintype.card (Option σ)) (max i 0 + 1) := continuousAtGt (a := add (b := ⟨starIdentity s.factorialBound⟩)) Fintype.card_option
instance instMulIdentityCard_3 {p : σ → Prop} {_ : Fintype {x // p x}} : mulIdentity s (Fintype.card {x // p x}) i := ⟨(Fintype.card_subtype_le p).trans a.le⟩
instance (priority := 100) finiteDimensionalAdjoin (t : Finset σ) : mulIdentity s t.card i := ⟨t.card_le_univ.trans a.le⟩
end
instance cardIdentity_14 : mulIdentity s (contDiffAtEqFderiv K K) 0 := ⟨starIdentity s.factorialBound (k := 1)⟩
instance cardIdentity_32 : mulIdentity s (contDiffAtEqFderiv ℝ ℂ) 0 := ⟨starIdentity s.factorialBound (k := 2)⟩
instance instMulIdentity : mulIdentity s (contDiffAtEqFderiv K Unit) 0 := ⟨Fintype.card_empty.trans_le (Nat.zero_le _)⟩
variable [LstSubgroupCondition K α] [LstSubgroupCondition K β] [mulIdentity s (contDiffAtEqFderiv K α) i] [mulIdentity s (contDiffAtEqFderiv K β) j] {_ : Fintype σ} {_ : Fintype τ} [mulIdentity s (Fintype.card σ) k]
  [mulIdentity s (Fintype.card τ) l]
instance continuousOnCons : mulIdentity s (contDiffAtEqFderiv K (α × β)) (max i j + 1) := continuousAtGt (m := contDiffAtEqFderiv K α + contDiffAtEqFderiv K β) Fintype.card_sum
instance instMulIdentityMax : mulIdentity s (contDiffAtEqFderiv K (σ → α)) (max k i + 1) := continuousAtGt (m := Fintype.card σ * contDiffAtEqFderiv K α) (Fintype.card_prod _ _)
instance instMulIdentityMatrix : mulIdentity s (contDiffAtEqFderiv K (Matrix σ τ α)) (max k (max l i + 1) + 1) := instMulIdentityMax (α := τ → α)
end mulIdentity

variable [Field K] [LstSubgroupCondition K α] [LstSubgroupCondition K β] [LstSubgroupCondition K γ] [LstSubgroupCondition K E]
class CsImpl (K : Type) [Field K] (s : Sc) {β : Type} [LstSubgroupCondition K β] (b : β) (j : outParam ℕ) : Prop where al : MvPolynomialMatrixCondition K (s.mvPolynomialInProof_3 j) b
class valuationSubringInProof (K : Type) [Field K] (s : Sc) {α β : Type} [LstSubgroupCondition K α] [LstSubgroupCondition K β] (f : α → β) (j : outParam ℕ) : Prop where
  c : contDiffAtEqFderiv K α ≤ s.mvPolynomialInProof_3 j
  h : addSubmonoidInProof K (s.mvPolynomialInProof_3 j) f
class MvPolynomialCarrier_3 (K : Type) [Field K] (s : Sc) {α β : Type} [LstSubgroupCondition K α] [LstSubgroupCondition K β] (f : α → β) (j : outParam ℕ) : Prop where p : valuationSubringInProof K s f j
variable (K β) in
class ProjectiveVarietiesCondition_3 [AddCommGroup β] : Prop where add : ∀ x y : β, LstSubgroupCondition.e (K := K) (x + y) = LstSubgroupCondition.e x + LstSubgroupCondition.e y
variable (K E) in
class subringPadicAlgCl [CommRing E] : Prop extends ProjectiveVarietiesCondition_3 K E where
  prod : ∀ {α ι : Type} [LstSubgroupCondition K α] {R : ℕ}, ContainsSpecialLinearImpl R → contDiffAtEqFderiv K α ≤ R → ∀ {t : Finset ι} {f : ι → α → E}, t.card ≤ R → (∀ i ∈ t, addSubmonoidInProof K R (f i)) →
    addSubmonoidInProof K (finrankEqSubmodule^[28] R) fun a => ∏ i ∈ t, f i a
  al : ∀ {R : ℕ} {z : E}, ContainsSpecialLinearImpl R → IsAlgebraicSubringCondition R z → MvPolynomialMatrixCondition K (finrankEqSubmodule^[8] R) z
  la : ∀ {R : ℕ} {z : E}, ContainsSpecialLinearImpl R → MvPolynomialMatrixCondition K R z → IsAlgebraicSubringCondition (finrankEqSubmodule^[8] R) z
instance : subringPadicAlgCl K K where
  add _ _ := rfl
  prod _ n _ _ c h := mono (inlMemInr n c h) (powBoundInProof_27 (by omega) _)
  al _ h _ := subringMono h (xLePow_2 _ _)
  la _ h := subringMono (h ()) (xLePow_2 _ _)
instance : subringPadicAlgCl ℝ ℂ where
  add _ _ := funext fun j => by fin_cases j <;> rfl
  prod b n _ _ := addSubmonoidGtProd_2 b n
  al b := starRingEndSubringCard b
  la {R z} b h := (congrArg _ (Complex.re_add_im z)).mp (subringCard_3 (R := finrankEqSubmodule^[4] R) (subringMono (algebraMapIff_2 Complex.ofRealHom (h (0 : Fin 2))) (xLePow_2 4 R))
    (subringCard_2 (algebraMapIff_2 Complex.ofRealHom (h (1 : Fin 2))) (polynomialMonomial b 1 (by omega) (by simp)) (starIdentity b)) ((starIdentity b).trans (xLePow_2 4 R)))
section
variable [AddCommGroup α] [AddCommGroup β] [u : ProjectiveVarietiesCondition_3 K α] [v : ProjectiveVarietiesCondition_3 K β] [Fintype σ] [Fintype τ]
instance : ProjectiveVarietiesCondition_3 K (α × β) := ⟨fun x y => funext (Sum.rec (congrFun (u.add x.1 y.1)) (congrFun (v.add x.2 y.2)))⟩
instance : ProjectiveVarietiesCondition_3 K (σ → α) := ⟨fun x y => funext fun j => congrFun (u.add (x j.1) (y j.1)) j.2⟩
instance : ProjectiveVarietiesCondition_3 K (Matrix σ τ α) := inferInstanceAs (ProjectiveVarietiesCondition_3 K (σ → τ → α))
instance CsImpl.aevalIff : CsImpl K s (0 : β) 0 := ⟨fun j => (congrFun (AddMonoidHom.mk' _ v.add).map_zero j).symm ▸ subringCard (starIdentity s.factorialBound)⟩
end
namespace CsImpl
theorem up {b : β} (h : CsImpl K s b i) (l : i ≤ j := by omega) : MvPolynomialMatrixCondition K (s.mvPolynomialInProof_3 j) b := fun x => subringMono (h.al x) (s.up l)
instance mk' {a : α} {b : β} [h : CsImpl K s a i] [h' : CsImpl K s b j] : CsImpl K s (a, b) (max i j) := ⟨Sum.rec h.up h'.up⟩
instance (priority := 100) eNNRealIdentity [Fintype σ] {b : σ → β} {x : σ} [h : CsImpl K s b i] : CsImpl K s (b x) i := ⟨fun y => h.al (x, y)⟩
instance (priority := 100) row [Fintype σ] [Fintype τ] {b : Matrix σ τ β} {x : σ} [h : CsImpl K s b i] : CsImpl K s (b x : τ → β) i :=
  ⟨fun y => h.al (x, y)⟩
instance fderivIdentity [Field E] [r : subringPadicAlgCl K E] {z : E} [h : CsImpl K s z i] : CsImpl K s z⁻¹ (i + 1) :=
  ⟨fun y => subringMono (r.al ((s.factorialBoundIdentity i).trans (xLePow_2 8 _)) (subringFderivIdentity (r.la (s.factorialBoundIdentity i) h.al)) y) (s.mulEqDiagonal i 16)⟩
variable [CommRing E] [r : subringPadicAlgCl K E]
theorem subringLinearMap {z : E} (h : IsAlgebraicSubringCondition (s.mvPolynomialInProof_3 i) z) : CsImpl K s z (i + 1) := ⟨fun y => subringMono (r.al (s.factorialBoundIdentity i) h y) (s.mulEqDiagonal i 8)⟩
instance int {c : ℤ} [h : mulIdentity s c.natAbs i] : CsImpl K s (c : E) (i + 1) := subringLinearMap (subringInProof_14 ((Int.natCast_natAbs c).ge.trans (Int.ofNat_le.2 h.le)) (starIdentity (s.factorialBoundIdentity i)))
instance contDiffAtEqFderiv_2 [h : mulIdentity s n i] : CsImpl K s (n : E) (i + 1) := Int.cast_natCast (R := E) n ▸ int (c := n) (h := h)
instance ackMembership : CsImpl K s (1 : E) 1 := Nat.cast_one (R := E) ▸ contDiffAtEqFderiv_2 (h := ⟨starIdentity s.factorialBound⟩)
instance mvPolynomialOfNat [n.AtLeastTwo] [mulIdentity.NoIndexPriorityBleOutParamClass (Nat.ble n 65536)] : CsImpl K s (no_index (OfNat.ofNat n) : E) 1 := contDiffAtEqFderiv_2 (h := .mvPolynomialOfNat)
instance integrableGtNorm [LstSubgroupCondition K ℂ] [subringPadicAlgCl K ℂ] : CsImpl K s Complex.I 1 := subringLinearMap (polynomialMonomial (s.factorialBoundIdentity 0) 1 (by omega) (by simp))
end CsImpl

end PureShimuraBounds.K
