import P.PureShimuraBounds.SpreadingOutSubrings.LiePlaceMaxCondition
import P.PureShimuraBounds.SpreadingOutSubrings.PriorityUp
import P.PureShimuraBounds.ZariskiClosureBounds.MatrixEqSpan
import P.PureShimuraBounds.SpreadingOutSubrings.RankLeMinpoly
import P.PureShimuraBounds.SpreadingOutSubrings.AlgebraicNumbers
import P.PureShimuraBounds.CongruenceSpans.DifferentialRatFunc

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.C.J
open Matrix PureShimura PureShimura.IntegralLieConnections
structure toLexInProof (U : Type) (n N : ℕ) where
  casesZero : Fin n → U → U → Prop
  z : Fin n → U
  β : Fin N → U
  finiteIndexInProof_6 : Fin n → Fin N → U
  h : ∀ l r, casesZero l (β r) (finiteIndexInProof_6 l r)
abbrev submoduleInProof_28 (n : ℕ) := Bool ⊕ Fin n
abbrev elimAddCases (U : Type) (n : ℕ) := (Option (Fin n) × U × U) ⊕ (Fin n × Fin n)
section
variable {U A A' : Type} [Fintype U] [CommRing A] [CommRing A'] {n N : ℕ} (I : toLexInProof U n N)
def InlInrCondition_4 (w : submoduleInProof_28 n → Matrix U (Fin N) A) (κ : Option (Fin n) → Matrix U U A) (T : Matrix (Fin n) (Fin n) A)
    (Γ : Fin n → Matrix (Fin N) (Fin N) A) (e : Matrix (Fin N) (Fin N) A) : Prop :=
  (∀ i u u', I.casesZero i u u' → (w (.inl false) * Γ i + w (.inr i)) u = w (.inl false) u') ∧
  w (.inl true) * e = κ none * w (.inl false) ∧
  (κ none * w (.inl false)).submatrix I.z id = T * (w (.inl false)).submatrix I.z id ∧
  ∀ i, (κ (some i) * w (.inl false) + κ none * (w (.inl false) * Γ i + w (.inr i))).submatrix I.β id =
    ∑ l, T l i • (κ none * w (.inl false)).submatrix (I.finiteIndexInProof_6 l) id
def rowInProof (w : submoduleInProof_28 n → Matrix U (Fin N) A) (k : elimAddCases U n → A) := InlInrCondition_4 I w (fun o => of fun u v => k (.inl (o, u, v))) (of fun b i => k (.inr (b, i)))
def iSqEval (π : A →+* A) (d : Fin n → Derivation ℤ A A) : submoduleInProof_28 n → A → A
  | .inl false => id
  | .inl true => π
  | .inr i => d i
def cardBound_4 (d : Fin n → Derivation ℤ A A) (κ : U → U → A) (t : Fin n → A) : elimAddCases U n → A
  | .inl (none, u, v) => κ u v
  | .inl (some i, u, v) => d i (κ u v)
  | .inr (b, i) => d i (t b)
variable {I} {w : submoduleInProof_28 n → Matrix U (Fin N) A} {k : elimAddCases U n → A} {Γ : Fin n → FlipCondition N A} {e : FlipCondition N A} (φ : A →+* A')
theorem rowInProof.map (h : rowInProof I w k Γ e) : rowInProof I (fun o => (w o).map φ) (φ ∘ k) (fun i => (Γ i).map φ) (e.map φ) := by
  obtain ⟨a, b, c, d⟩ := h
  refine ⟨fun i u u' n => funext fun k => ?_, Matrix.ext fun p k => ?_, Matrix.ext fun p k => ?_, fun i => Matrix.ext fun p k => ?_⟩
  on_goal 1 => have := congrArg φ (congrFun (a i u u' n) k)
  on_goal 2 => have := congrArg φ (congrFun₂ b p k)
  on_goal 3 => have := congrArg φ (congrFun₂ c p k)
  on_goal 4 => have := congrArg φ (congrFun₂ (d i) p k)
  all_goals simpa only [Matrix.mul_apply, Matrix.add_apply, Matrix.map_apply, submatrix_apply, id, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum,
    map_mul, map_add, of_apply, Function.comp_apply] using this
theorem rowInProof.keyMvPolynomial (f : Function.Injective φ) (h : rowInProof I (fun o => (w o).map φ) (φ ∘ k) (fun i => (Γ i).map φ) (e.map φ)) :
    rowInProof I w k Γ e := by
  obtain ⟨a, b, c, d⟩ := h
  refine ⟨fun i u u' n => funext fun k => f ?_, Matrix.ext fun p k => f ?_, Matrix.ext fun p k => f ?_,
    fun i => Matrix.ext fun p k => f ?_⟩
  on_goal 1 => have := congrFun (a i u u' n) k
  on_goal 2 => have := congrFun₂ b p k
  on_goal 3 => have := congrFun₂ c p k
  on_goal 4 => have := congrFun₂ (d i) p k
  all_goals simpa only [Matrix.mul_apply, Matrix.add_apply, Matrix.map_apply, submatrix_apply, id, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum,
    map_mul, map_add, of_apply, Function.comp_apply] using this
theorem rowInProof.gam (h : rowInProof I w k Γ e) (i : Fin n) : (w (.inl false)).submatrix I.β id * Γ i =
    (w (.inl false)).submatrix (I.finiteIndexInProof_6 i) id - (w (.inr i)).submatrix I.β id :=
  eq_sub_of_add_eq (funext fun r => h.1 i _ _ (I.h i r))
omit [Fintype U] in
theorem solve {B X : FlipCondition N A} {Y : FlipCondition N A'} (u : IsUnit B.det) (h : B.map φ * Y = X.map φ) : Y = (B⁻¹ * X).map φ := by
  rw [Matrix.map_mul, ← h, ← Matrix.mul_assoc, ← Matrix.map_mul, nonsing_inv_mul _ u, Matrix.map_one _ φ.map_zero φ.map_one,
    Matrix.one_mul]
theorem transitionMapImpl (f : Function.Injective φ) (u : ∀ b, IsUnit ((w (.inl b)).submatrix I.β id).det)
    (h : ∃ Γ e, rowInProof I (fun o => (w o).map φ) (φ ∘ k) Γ e) : ∃ Γ e, rowInProof I w k Γ e := by
  obtain ⟨Γ, e, h⟩ := h
  have a := funext fun i => solve φ (u false) (Y := Γ i) (X := (w (.inl false)).submatrix (I.finiteIndexInProof_6 i) id - (w (.inr i)).submatrix I.β id)
    ((h.gam i).trans (Matrix.map_sub _ φ.map_sub _ _).symm)
  have b := solve φ (u true) (Y := e) (X := ((of fun u v => k (.inl (none, u, v))) * w (.inl false)).submatrix I.β id)
    ((congrArg (·.submatrix I.β id) h.2.1).trans (congrArg (submatrix · I.β id)
      (Matrix.map_mul (f := φ) (L := of fun u v => k (.inl (none, u, v))) (M := w (.inl false))).symm))
  rw [a, b] at h
  exact ⟨_, _, h.keyMvPolynomial φ f⟩

theorem zilberPinkConjectureEqToL {α β γ : Type} [Fintype β] (d : Derivation ℤ A A) (M : Matrix α β A) (M' : Matrix β γ A) :
    (M * M').map d = M.map d * M' + M * M'.map d := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.map_apply, map_sum, Derivation.leibniz, smul_eq_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring
variable {π : A →+* A} {d : Fin n → Derivation ℤ A A} {κ : Matrix U U A} {t : Fin n → A} {j : Matrix U (Fin N) A}
theorem traceIdentity_5 {m : ℕ} {ρ : Matrix U (Fin m) A} {V : Matrix (Fin N) (Fin m) A} {W : Matrix (Fin m) (Fin N) A} {g : FlipCondition m A}
    (fIff : j * V = ρ) (valuationLePow_2 : V * W = 1) (a : ∀ i u u', I.casesZero i u u' → ρ.map (d i) u = ρ u') (b : ρ.map π * g = κ * ρ)
    (c : ∀ b, (κ * ρ) (I.z b) = ∑ i, d i (t b) • ρ (I.z i))
    (e : ∀ i r, (κ * ρ).map (d i) (I.β r) = ∑ l, d i (t l) • (κ * ρ) (I.finiteIndexInProof_6 l r)) :
    ∃ Γ e, rowInProof I (fun o => j.map (iSqEval π d o)) (cardBound_4 d κ t) Γ e := by
  have w1Impl : ρ * W = j := by rw [← fIff, Matrix.mul_assoc, valuationLePow_2, Matrix.mul_one]
  have w2Impl : ∀ i, j * (V.map (d i) * W) + j.map (d i) = ρ.map (d i) * W := fun i => by
    rw [← fIff, zilberPinkConjectureEqToL, Matrix.add_mul, Matrix.mul_assoc, valuationLePow_2, Matrix.mul_one, Matrix.mul_assoc, add_comm]
  have submoduleExpSym : κ * j = κ * ρ * W := by rw [Matrix.mul_assoc, w1Impl]
  refine ⟨fun i => V.map (d i) * W, V.map π * g * W, fun i u u' h => ?_, ?_, ?_, fun i => ?_⟩
  · exact (congrFun (w2Impl i) u).trans ((congrArg (· ᵥ* W) (a i u u' h)).trans (congrFun w1Impl u'))
  · change j.map π * _ = κ * j
    rw [submoduleExpSym, ← b, ← fIff, Matrix.map_mul]
    simp only [Matrix.mul_assoc]
  · change (κ * j).submatrix I.z id = (of fun b i => d i (t b)) * j.submatrix I.z id
    rw [submoduleExpSym, ← w1Impl]
    funext p
    refine (congrArg (· ᵥ* W) (c p)).trans (funext fun q => ?_)
    simp only [sum_vecMul, smul_vecMul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mul_apply (M := of fun b i => d i (t b))]
    rfl
  · change (κ.map (d i) * j + κ * (j * (V.map (d i) * W) + j.map (d i))).submatrix I.β id =
      ∑ l, d i (t l) • (κ * j).submatrix (I.finiteIndexInProof_6 l) id
    rw [w2Impl, submoduleExpSym, ← w1Impl, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.add_mul, ← zilberPinkConjectureEqToL]
    funext p
    refine (congrArg (· ᵥ* W) (e i p)).trans (funext fun q => ?_)
    simp only [sum_vecMul, smul_vecMul, Finset.sum_apply, Pi.smul_apply, Matrix.sum_apply]
    rfl
theorem flat (h : rowInProof I (fun o => j.map (iSqEval π d o)) (cardBound_4 d κ t) Γ e) {Z : FlipCondition N A} (z : Z * j.submatrix I.β id = 1)
    (ch : ∀ i a, d i (π a) = ∑ l, d i (t l) * π (d l a)) (i : Fin n) :
    e.map (d i) + e * Γ i = (∑ l, d i (t l) • (Γ l).map π) * e := by
  have b : ∀ f : Fin N → U, (j.submatrix f id).map π * e = (κ * j).submatrix f id := fun f => congrArg (·.submatrix f id) h.2.1
  have g : ∀ l, j.submatrix I.β id * Γ l = j.submatrix (I.finiteIndexInProof_6 l) id - (j.submatrix I.β id).map (d l) := h.gam
  have c : ((κ * j).submatrix I.β id).map (d i) + (κ * j).submatrix I.β id * Γ i = ∑ l, d i (t l) • (κ * j).submatrix (I.finiteIndexInProof_6 l) id := by
    refine Eq.trans ?_ (h.2.2.2 i)
    change ((κ * j).map (d i) + κ * j * Γ i).submatrix I.β id = (κ.map (d i) * j + κ * (j * Γ i + j.map (d i))).submatrix I.β id
    rw [zilberPinkConjectureEqToL, Matrix.mul_add, Matrix.mul_assoc, add_assoc, add_comm (κ * j.map _)]
  have f : ((j.submatrix I.β id).map π).map (d i) = ∑ l, d i (t l) • ((j.submatrix I.β id).map (d l)).map π :=
    Matrix.ext fun p q => by rw [Matrix.sum_apply]; exact ch i _
  have z' : Z.map π * (j.submatrix I.β id).map π = 1 := by rw [← Matrix.map_mul, z, Matrix.map_one _ π.map_zero π.map_one]
  simp only [← b] at c
  generalize j.submatrix I.β id = B at *
  refine (IsUnit.of_mul_eq_one_right _ z').mul_left_cancel ?_
  rw [zilberPinkConjectureEqToL, f, add_assoc, ← eq_sub_iff_add_eq', mul_assoc, ← mul_add] at c
  rw [c]
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, ← mul_assoc, ← Matrix.map_mul, g,
    Matrix.map_sub _ π.map_sub, sub_mul, smul_sub, Finset.sum_sub_distrib]

section
variable {P : RangeIsAlgClosedCondition A N n} (ok : P.SubringLamCondition)
include ok
theorem tj (i : Fin n) (r : MatrixMvPolynomialCondition N A) : (of fun j => (P.d i ∘ r + r ᵥ* P.Γ i) ᵥ* P.c j) =
    (of fun j => r ᵥ* P.c j).map (P.d i) + (of fun j => r ᵥ* P.c j) * P.Γ i + (P.Γ i)ᵀ * of fun j => r ᵥ* P.c j := by
  funext j
  have a : (of fun j => r ᵥ* P.c j).map (P.d i) j = (P.d i ∘ r) ᵥ* P.c j + r ᵥ* (P.c j).map (P.d i) :=
    congrFun (zilberPinkConjectureEqToL (P.d i) (of fun _ : Unit => r) (P.c j)) ()
  have b : ((P.Γ i)ᵀ * of fun j => r ᵥ* P.c j) j = r ᵥ* continuousInProof_2 P.c ((P.Γ i)ᵀ j) := by
    rw [continuousInProof_2, vecMul_sum]
    funext k
    simp only [vecMul_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mul_apply, of_apply]
  change (P.d i ∘ r + r ᵥ* P.Γ i) ᵥ* P.c j = (of fun j => r ᵥ* P.c j).map (P.d i) j + (r ᵥ* P.c j) ᵥ* P.Γ i +
    ((P.Γ i)ᵀ * of fun j => r ᵥ* P.c j) j
  rw [a, b, add_vecMul, vecMul_vecMul, vecMul_vecMul, sub_eq_iff_eq_add.1 (ok.aevalEqPolynomial i j), vecMul_add, vecMul_add]
  abel
theorem uEqToLex [NoZeroDivisors A] [CharZero A] : ∃ X : Matrix (Fin N) (Fin n) A, P.l * X = 1 := by
  have a : continuousInProof_2 P.c P.h *ᵥ P.h = 0 := funext fun k => by
    refine add_self_eq_zero.1 ?_
    simp only [continuousInProof_2, mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
    nth_rewrite 1 [Finset.sum_comm]
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by rw [ok.lie.1 i j k]; ring
  have b : P.l *ᵥ P.h = 0 := neg_eq_zero.1 (by rw [← neg_mulVec, ← ok.grImpl.2, ← mulVec_mulVec, a, mulVec_zero])
  refine ⟨(of fun i => P.d i ∘ P.h - P.Γ i *ᵥ P.h)ᵀ, Matrix.ext fun p i => ?_⟩
  have c : P.d i (P.l p ⬝ᵥ P.h) = (P.d i ∘ P.l p) ⬝ᵥ P.h + P.l p ⬝ᵥ (P.d i ∘ P.h) :=
    congrFun₂ (zilberPinkConjectureEqToL (P.d i) P.l (of fun k (_ : Unit) => P.h k)) p ()
  have e : (P.d i ∘ P.l p + P.l p ᵥ* P.Γ i) ⬝ᵥ P.h = _ := ok.flipCondition i p
  rw [show P.l p ⬝ᵥ P.h = 0 from congrFun b p, map_zero] at c
  rw [add_dotProduct, ← dotProduct_mulVec] at e
  change P.l p ⬝ᵥ (P.d i ∘ P.h - P.Γ i *ᵥ P.h) = _
  rw [dotProduct_sub, Matrix.one_apply]
  simp only [eq_comm (a := p)]
  split_ifs at e ⊢ <;> linear_combination -c - e
end
end

open K (mulIdentity CsImpl valuationSubringInProof MvPolynomialCarrier_3 logDet submoduleInProof_4 IsAlgebraicCoeffCondition sAImpl monoMvPolynomial Sc aMembership_2 subgroupEquivEval)
open GradedRingModels (subgroupInProof SubgroupMatRangeMatData Is AlgebraicNumbersImpl)
open M (inlEqPow modelInProof_2 GeneralPositionImpl submoduleAddSubmonoid SubringMonoCondition)
structure filterInProof_5 (F : ℕ → ℕ) : Prop where
  g : submoduleCompletion F
  coeffEqSign : K.SubringAddSubmonoidCondition
  wi : K.ContainsSpecialLinearElimCard
  tendstoGtAtTop : K.SubringContainsSpecialLinear_6
  r1 : M.SubringMatrixCondition_5 F
  fractionRingAlgebraMap : AlgebraicIndependentAdjoinCondition_2 F
  tendstoGtCoeff : CardValCondition F
section
variable {F : ℕ → ℕ} {R R' : ℕ} {α β γ σ : Type} [LstSubgroupCondition ℂ α] [LstSubgroupCondition ℂ β] [LstSubgroupCondition ℂ γ] [Fintype σ] {a : α} {x : β}
theorem impAevalIff (h : SubmoduleMatrixCondition ℂ R a x) (l : R ≤ R') : SubmoduleMatrixCondition ℂ R' a x := fun j => (h j).imp fun _ k => ⟨AckLeAckLtAckRightTheory.matrixInProof_46 k.1 l, k.2⟩
theorem recInProof_5 {y : σ → β} : SubmoduleMatrixCondition ℂ R a y ↔ ∀ i, SubmoduleMatrixCondition ℂ R a (y i) := ⟨fun h i j => h (i, j), fun h j => h j.1 j.2⟩
theorem recInProof_6 {y : γ} (h : SubmoduleMatrixCondition ℂ R a x) (h' : SubmoduleMatrixCondition ℂ R a y) : SubmoduleMatrixCondition ℂ R a (x, y) := Sum.rec h h'
theorem mvPolynomialRename_14 {c : γ} (h : SubmoduleMatrixCondition ℂ R x c) : SubmoduleMatrixCondition ℂ R (a, x) c := fun j => by
  obtain ⟨P, p, e, t, n⟩ := h j
  have v : ∀ t : ℂ, ev (K := ℂ) ((a, x), t) (MvPolynomial.rename (Sum.map Sum.inr id) P) = ev (x, t) P := fun t =>
    (MvPolynomial.eval_rename _ _ _).trans (congrArg (MvPolynomial.eval · P) (funext (Sum.rec (fun _ => rfl) fun _ => rfl)))
  exact ⟨_, AckLeAckLtAckRightTheory.submoduleRename (Sum.inr_injective.sumMap Function.injective_id) p, (v _).trans e, t, (v t).trans_ne n⟩
variable (H : filterInProof_5 F) (b : ContainsSpecialLinearImpl R) {f : β → γ} (i : ℕ) (hf : submoduleInProof_4 intermediateFieldInProof_2 (sAImpl ((monoMvPolynomial H.g b).factorialBoundIdentity i)) f 30)
theorem relIntermediateField (j : ℕ) (l : j ≤ 36 := by omega) : A j ((monoMvPolynomial H.g b).mvPolynomialInProof_3 i) ≤ (monoMvPolynomial H.g b).mvPolynomialInProof_3 (i + 4) :=
  (K.powBoundInProof_5 H.g (n := 4) l _).trans_eq ((Function.iterate_add_apply F 4 i R).symm.trans (congrArg (F^[·] R) (add_comm 4 i)))
include hf
theorem mvPolynomialInProof_751 (x : β) : SubmoduleMatrixCondition ℂ (A 32 ((monoMvPolynomial H.g b).mvPolynomialInProof_3 i)) x (f x) :=
  ((H.wi β γ _ ((sAImpl ((monoMvPolynomial H.g b).factorialBoundIdentity i)).factorialBoundIdentity 30) (mulIdentity.submatrixIdentity hf.g.c).le (mulIdentity.r hf.g.c).le _ hf.g.h () x _ rfl).2
    (Set.countable_singleton (f x))).1
theorem isAlgClosedIsLocalRing (c : contDiffAtEqFderiv ℂ α ≤ R) (h : SubmoduleMatrixCondition ℂ ((monoMvPolynomial H.g b).mvPolynomialInProof_3 i) a x) : SubmoduleMatrixCondition ℂ ((monoMvPolynomial H.g b).mvPolynomialInProof_3 (i + 5)) a (f x) := fun j =>
  impAevalIff (H.r1 α β _ ((monoMvPolynomial H.g b).factorialBoundIdentity (i + 4)) (c.trans ((monoMvPolynomial H.g b).up (i := 0))) ((mulIdentity.submatrixIdentity hf.g.c).le.trans (relIntermediateField H b i 30)) a x _
    (impAevalIff h (monoMvPolynomial H.g b).up) (mvPolynomialRename_14 fun _ => impAevalIff (mvPolynomialInProof_751 H b i hf x) (relIntermediateField H b i 32) j)) ((monoMvPolynomial H.g b).succImpl _).ge ()
theorem isAlgebraicInProof_13 (h : MvPolynomialMatrixCondition ℂ ((monoMvPolynomial H.g b).mvPolynomialInProof_3 i) x) : MvPolynomialMatrixCondition ℂ ((monoMvPolynomial H.g b).mvPolynomialInProof_3 (i + 4)) (f x) := fun j =>
  AckLeAckLtAckRightTheory.subringMono (H.tendstoGtAtTop.1 β γ _ ((sAImpl ((monoMvPolynomial H.g b).factorialBoundIdentity i)).factorialBoundIdentity 32) ((mulIdentity.submatrixIdentity hf.g.c).le.trans (AckLeAckLtAckRightTheory.monotoneInProof_5 (by omega) _))
    ((mulIdentity.r hf.g.c).le.trans (AckLeAckLtAckRightTheory.monotoneInProof_5 (by omega) _)) x _ (fun j => AckLeAckLtAckRightTheory.subringMono (h j) (AckLeAckLtAckRightTheory.rBound_3 32 _)) (mvPolynomialInProof_751 H b i hf x) j)
    (relIntermediateField H b i 33)
end

section
variable {T : subgroupInProof} {m : T.AlgebraicNumbersMatrixIntermediate} {n R R' : ℕ} (a : subalgebraInProof_5 m n) {x ξ : T.X} {B : Subgroup T.G} {ι : Type}
theorem modelInProof_7 (h : modelInProof_2 m R) (l : R ≤ R') : modelInProof_2 m R' :=
  ⟨h.1.trans l, h.2.1.trans l, h.2.2.1.trans l, h.2.2.2.1.trans l, h.2.2.2.2.1.trans l, K.P.eqvAddSubmonoid h.2.2.2.2.2 l⟩
theorem addSubmonoidIdentity_2 {f : T.R} (h : submoduleAddSubmonoid m R f) : ∃ p : (m.κ → ℂ) → ℂ, addSubmonoidInProof ℂ R p ∧ ∀ x, T.ev x f = p (inlEqPow m x) := by
  obtain ⟨P, p, rfl⟩ := h
  refine ⟨fun y => MvPolynomial.aeval y P, fun _ => ⟨MvPolynomial.rename (·, ()) (MvPolynomial.map (algebraMap AlgebraicNumbersImpl ℂ) P),
    AckLeAckLtAckRightTheory.submoduleRename (Prod.mk_left_injective ()) ⟨le_trans (Finset.sup_mono (MvPolynomial.support_map_subset _ _)) p.1, fun μ => ?_⟩,
    fun y => ((MvPolynomial.eval_rename (·, ()) (fun j => y j.1) _).trans (MvPolynomial.eval_map (algebraMap AlgebraicNumbersImpl ℂ) y P)).symm⟩, fun x => mvPolynomialIdentity_233 m x P⟩
  rw [MvPolynomial.coeff_map]
  exact K.P.algebraMapIff_2 _ (p.2 μ)
theorem matrixInProof_593 : T.matrixInProof_16 (T.k * (T.n + 1) + 2) (m.z (a.I 0) * m.J a.I) := by
  rw [mul_comm (m.z _)]
  exact matrixInProof_589 (j := 1) (IntegralExpansions.P.matrixInProof_181 a.I) (m.z1Impl _)
theorem subalgebraInProof_70 (h : GeneralPositionImpl ξ) (hx : a.subalgebraInProof x) (g : T.G) : a.subalgebraInProof (g • ξ) := fun e => hx (by
  rw [← inv_inv g, ← smulInvSmulEq, map_eq_zero_iff _ h, map_eq_zero_iff _ (T.ρ _).injective] at e
  rw [e, map_zero])
theorem valAlgebraMap (q : AlgebraicNumbersImpl) : Val B x (algebraicNumbers_7 T q) q := ⟨0, _, fun g _ => (T.ρ g).commutes q, 1, mapOneSubgroupMem, matrixAlgebraMap_7 q, matrixInProof_467,
  by simp, by rw [map_one, mul_one, algebraicNumbersEqAlgebraMap_2], by rw [map_one, mul_one]; exact ((T.ev x).commutes q).symm⟩
theorem algebraMapEqSum (s : Finset ι) {f : ι → T.F} {v : ι → ℂ} (h : ∀ i, Val B x (f i) (v i)) : Val B x (∑ i ∈ s, f i) (∑ i ∈ s, v i) :=
  Finset.sum_hom_rel (r := Val B x) valInProof_13 fun i _ _ => valInProof_12 (h i)
theorem algebraicNumbersIdentity_14 [Fintype ι] {g : T.G} {π : T.F →+* T.F} (p : PbImpl g π) (o : submoduleInProof_28 n) (c : ι → AlgebraicNumbersImpl) (f : ι → T.F) :
    iSqEval π a.d o (∑ i, algebraicNumbers_7 T (c i) * f i) = ∑ i, algebraicNumbers_7 T (c i) * iSqEval π a.d o (f i) := by
  have e : ∀ q, π (algebraicNumbers_7 T q) = algebraicNumbers_7 T q := fun q => T.φ.injective (by
    rw [p, algebraicNumbersEqAlgebraMap_2, P.isFractionRingRingEquivOfRingEquivEq]; exact congrArg _ ((T.ρ _).commutes q))
  rcases o with (_ | _) | i
  exacts [rfl, by simp only [iSqEval, map_sum, map_mul, e], by
    simp only [iSqEval, map_sum, Derivation.leibniz, valueEqZero_185, mul_zero, add_zero, smul_eq_mul]]
abbrev ProjectiveVarietiesCondition (κ : Type) [Fintype κ] (R d : ℕ) := {p : Fin (R + 1) × (κ → Fin (R * d + 1)) // ∑ i, (p.2 i).1 = d * p.1.1}
def valuationStrictBound {κ : Type} [Fintype κ] (R d : ℕ) (i : κ) (p : (κ → ℂ) → ℂ) (y : κ → ℂ) (μ : ProjectiveVarietiesCondition κ R d) : ℂ :=
  (∏ j, y j ^ (μ.1.2 j).1) / (y i * p y) ^ μ.1.1.1
open Classical in
theorem algebraicNumbersIdentity_16 (hx : a.subalgebraInProof x) (R : ℕ) {p : (m.κ → ℂ) → ℂ} (hp : ∀ x, T.ev x (m.J a.I) = p (inlEqPow m x)) :
    ∃ φ : ProjectiveVarietiesCondition m.κ R (T.k * (T.n + 1) + 2) → T.F, (∀ x, a.subalgebraInProof x → ∀ μ, Val m.Γ x (φ μ) (valuationStrictBound R _ (a.I 0) p (inlEqPow m x) μ)) ∧
      ∀ f, subringMvPolynomial_3 R m a (fun _ => True) f → ∃ c : _ → AlgebraicNumbersImpl, f = ∑ μ, algebraicNumbers_7 T (c μ) * φ μ := by
  have dg : ∀ μ : ProjectiveVarietiesCondition m.κ R (T.k * (T.n + 1) + 2), T.matrixInProof_16 ((T.k * (T.n + 1) + 2) * μ.1.1.1) (∏ j, m.z j ^ (μ.1.2 j).1) := fun μ s x => by
    simp only [← μ.2, map_prod, map_pow, matrixIffPow.1 (m.z1Impl _) s x, mul_pow, pow_one, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum]
  choose φ hφ using fun μ => (T.rangeIff _).2 ⟨_, _, _, dg μ, matrixInProof_543 (matrixInProof_593 a) μ.1.1.1, rfl⟩
  have finsuppStrictBound : ∀ e, T.ι ((m.z (a.I 0) * m.J a.I) ^ e) ≠ 0 := fun e => by rw [map_pow]; exact pow_ne_zero _ (valueNeZero_333 hx)
  refine ⟨φ, fun x h μ => ?_, ?_⟩
  · have e : T.ev x ((m.z (a.I 0) * m.J a.I) ^ μ.1.1.1) ≠ 0 := by rw [map_pow]; exact pow_ne_zero _ h
    refine ⟨_, _, Finset.prod_induction _ (· ∈ T.aevalEqU m.Γ) (fun _ _ => mulMembership_27) mapOneSubgroupMem fun j _ => powMembership_23 (P.fMembership_2 j) _, _,
      powMembership_23 (mulMembership_27 (P.fMembership_2 _) (m.matrixMorGt _)) _, dg μ, matrixInProof_543 (matrixInProof_593 a) _, e, by rw [hφ, div_mul_cancel₀ _ (finsuppStrictBound _)],
      (eq_div_iff e).1 ?_⟩
    simp only [valuationStrictBound, map_prod, map_pow, map_mul, hp, inlEqPow]
  rintro f ⟨e, le, Φ, fx, -, d, q⟩
  obtain ⟨Q, hQ, rfl⟩ : ∃ Q : MvPolynomial m.κ AlgebraicNumbersImpl, Q.IsHomogeneous (e * (T.k * (T.n + 1) + 2)) ∧ MvPolynomial.aeval m.z Q = Φ := by
    obtain ⟨Q, rfl⟩ : ∃ Q, MvPolynomial.aeval m.z Q = Φ := (Algebra.adjoin_range_eq_range_aeval AlgebraicNumbersImpl m.z).le ((m.full _).1 fx)
    have := fIdentity_29 d (fun i => matrixMvPolynomial_14 m (Q.homogeneousComponent_isHomogeneous i))
      ((congrArg _ Q.sum_homogeneousComponent.symm).trans (map_sum _ _ _))
    by_cases h : e * (T.k * (T.n + 1) + 2) ∈ Finset.range (Q.totalDegree + 1)
    exacts [⟨_, Q.homogeneousComponent_isHomogeneous _, (this.1 _ h).trans (if_pos rfl)⟩,
      ⟨0, MvPolynomial.isHomogeneous_zero _ _ _, (map_zero _).trans (this.2 h).symm⟩]
  have : Nonempty (ProjectiveVarietiesCondition m.κ R (T.k * (T.n + 1) + 2)) := ⟨⟨0, by simp⟩⟩
  choose! μ h1 h2 using fun ν (h : ν ∈ Q.support) => show ∃ μ : ProjectiveVarietiesCondition m.κ R (T.k * (T.n + 1) + 2), μ.1.1.1 = e ∧ ∀ j, (μ.1.2 j).1 = ν j from
    have s : ∑ j, ν j = e * (T.k * (T.n + 1) + 2) := by
      rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
      exact hQ (MvPolynomial.mem_support_iff.1 h)
    ⟨⟨(⟨e, Nat.lt_succ_of_le le⟩, fun j => ⟨ν j, Nat.lt_succ_of_le (((Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j)).trans_eq s).trans (Nat.mul_le_mul_right _ le))⟩), s.trans (mul_comm _ _)⟩, rfl, fun _ => rfl⟩
  refine ⟨fun μ' => ∑ ν ∈ Q.support with μ ν = μ', Q.coeff ν, Eq.trans (T.φ.injective ?_)
    ((Finset.sum_fiberwise Q.support μ fun ν => algebraicNumbers_7 T (Q.coeff ν) * φ (μ ν)).symm.trans (Finset.sum_congr rfl fun μ' _ => ?_))⟩
  · rw [← map_pow, ← eq_div_iff (finsuppStrictBound e)] at q
    rw [q, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', map_sum, map_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun ν h => ?_
    rw [map_mul, map_mul, algebraicNumbersEqAlgebraMap_2, hφ, h1 ν h, mul_div_assoc, Finset.prod_congr rfl fun j _ => congrArg (m.z j ^ ·) (h2 ν h j)]
  · rw [map_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun ν h => by rw [(Finset.mem_filter.1 h).2]
end

section
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
variable (s : Sc) [K.FInProof intermediateFieldInProof_2 s] {κ U V M : Type} [Fintype κ] [Fintype U] [Fintype V] [Fintype M] {n N R d : ℕ}
  [mulIdentity s (Fintype.card κ) 0] [mulIdentity s (Fintype.card U) 0] [mulIdentity s (Fintype.card V) 0] [mulIdentity s (Fintype.card M) 0] [mulIdentity s n 0] [mulIdentity s N 0]
theorem submoduleIntermediateField {α β : Type} [LstSubgroupCondition ℂ α] [LstSubgroupCondition ℂ β] {f : α → β} {j : ℕ} [h : IsAlgebraicCoeffCondition intermediateFieldInProof_2 s (fun p : α × Unit => f p.1) j] (l : j ≤ 26 := by decide) :
    submoduleInProof_4 intermediateFieldInProof_2 s f 30 :=
  have := mulIdentity.r h.p.g.c
  have := mulIdentity.submatrixIdentity (mulIdentity.submatrixIdentity h.p.g.c).le
  have i : valuationSubringInProof ℂ s (fun p : α × β => p) (max j j + 1) := .id'
  have q : MvPolynomialCarrier_3 ℂ s (fun p : α × β => ((p.1, ()), p.2)) (max j j + 1) :=
    ⟨i.c, Sum.rec (Sum.rec (fun y => i.h (.inl y)) (·.elim)) fun y => i.h (.inr y)⟩
  ⟨(h.p.g.comp _ _ _ (h' := q)).up⟩
open Classical in
theorem isForm_7 [mulIdentity s R 0] [mulIdentity s d 0] (i : κ) {p : (κ → ℂ) → ℂ} (h : addSubmonoidInProof ℂ R p) : submoduleInProof_4 intermediateFieldInProof_2 s (valuationStrictBound R d i p) 30 := by
  have := (valuationSubringInProof.subringLinearMap (s := s) h).comp
  unfold valuationStrictBound
  exact submoduleIntermediateField s
theorem submoduleIntermediateField_3 (c : U → V → M → ℂ) [CsImpl ℂ s c 0] : submoduleInProof_4 intermediateFieldInProof_2 s (fun v : M → ℂ => of fun u k => c u k ⬝ᵥ v) 30 := submoduleIntermediateField s
theorem inlGt_16 {C : Matrix U V ℂ → Prop} {Q : (submoduleInProof_28 n → Matrix U V ℂ) × (κ → ℂ) → Prop} {S : ((submoduleInProof_28 n × M) ⊕ κ → ℂ) → Prop}
    (c : ElimCardValuationSubringCondition (s.mvPolynomialInProof_3 0) C) (q : ElimCardValuationSubringCondition (s.mvPolynomialInProof_3 0) Q) (h : ElimCardValuationSubringCondition (s.mvPolynomialInProof_3 0) S) : logDet intermediateFieldInProof_2 s (fun _ (p : (M → ℂ) × (U → V → M → ℂ)) =>
      C (of fun u k => p.2 u k ⬝ᵥ p.1) ∧ ∀ v, S v → Q (fun o => of fun u k => p.2 u k ⬝ᵥ fun μ => v (.inl (o, μ)), v ∘ .inr)) 30 := by
  have := (logDet.subringLinearMap (s := s) c).comp
  have := (logDet.subringLinearMap (s := s) q).comp
  have := (logDet.subringLinearMap (s := s) h).comp
  exact logDet.up inferInstance (by decide)
variable (I : toLexInProof U n N)
def Cc (v : Matrix U (Fin N) ℂ) : Prop := ¬(v.submatrix I.β id).det = 0 ∧ ∃ X : Matrix (Fin N) (Fin n) ℂ, v.submatrix I.z id * X = 1
def Qq (p : (submoduleInProof_28 n → Matrix U (Fin N) ℂ) × (elimAddCases U n → ℂ)) : Prop :=
  (∀ b, ¬((p.1 (.inl b)).submatrix I.β id).det = 0) → ∃ Γ e, rowInProof I p.1 p.2 Γ e
theorem mvPolynomialInProof_529 : ElimCardValuationSubringCondition (s.mvPolynomialInProof_3 30) (Cc I) := by
  unfold Cc
  exact K.mvPolynomialValuationSubring s 30
theorem mvPolynomialInProof_481 : ElimCardValuationSubringCondition (s.mvPolynomialInProof_3 36) (Qq I) := by
  have : logDet intermediateFieldInProof_2 s (fun _ (p : (submoduleInProof_28 n → Matrix U (Fin N) ℂ) × (Option (Fin n) → Matrix U U ℂ) × Matrix (Fin n) (Fin n) ℂ) =>
      ∃ Γ e, InlInrCondition_4 I p.1 p.2.1 p.2.2 Γ e) 30 := by
    unfold InlInrCondition_4
    exact logDet.up inferInstance (by decide)
  have : logDet intermediateFieldInProof_2 s (fun _ (p : (submoduleInProof_28 n → Matrix U (Fin N) ℂ) × (elimAddCases U n → ℂ)) => ∃ Γ e, rowInProof I p.1 p.2 Γ e) 32 :=
    (this.comp _ (fun p : (submoduleInProof_28 n → Matrix U (Fin N) ℂ) × (elimAddCases U n → ℂ) =>
      (p.1, fun o => of fun u v => p.2 (.inl (o, u, v)), of fun b i => p.2 (.inr (b, i)))) _).up (by decide)
  unfold Qq
  exact aMembership_2 s 36
theorem submoduleGtSubmatrix : submoduleInProof_4 intermediateFieldInProof_2 s (fun v : Matrix U (Fin N) ℂ => v * (v.submatrix I.β id)⁻¹) 30 := submoduleIntermediateField s
theorem submoduleGtSum_10 (p q : Fin n → U) : submoduleInProof_4 intermediateFieldInProof_2 s (fun v : Matrix U (Fin N) ℂ =>
    of fun j k => ∑ i, (v (p i) k * v (q i) j - v (p i) j * v (q i) k)) 30 := submoduleIntermediateField s
theorem submoduleGtAdd_5 : submoduleInProof_4 intermediateFieldInProof_2 s (fun p : FlipCondition N ℂ × FlipCondition N ℂ × FlipCondition N ℂ => p.1 + p.2.1 * p.2.2 + p.2.2ᵀ * p.2.1) 30 := submoduleIntermediateField s
theorem traceGt : submoduleInProof_4 intermediateFieldInProof_2 s (fun c : Fin N → FlipCondition N ℂ => (of fun i j => (c i * c j).trace)⁻¹) 30 := submoduleIntermediateField s
theorem powGt_95 (u v : U) (i : κ) [mulIdentity s R 0] [mulIdentity s d 0] {q : (κ → ℂ) → ℂ} (h : addSubmonoidInProof ℂ R q) :
    submoduleInProof_4 intermediateFieldInProof_2 s (fun p : (Matrix U U ℂ × Matrix U (Fin N) ℂ × FlipCondition N ℂ) × (κ → ℂ) =>
      (p.1.1 * p.1.2.1 * p.1.2.2 * (p.1.1 * p.1.2.1)ᵀ) u v * (p.2 i * q p.2) ^ d) 30 := by
  have := (valuationSubringInProof.subringLinearMap (s := s) h).comp
  exact submoduleIntermediateField s
theorem submoduleIntermediateField_2 (p : Fin n → κ) (i : κ) : submoduleInProof_4 intermediateFieldInProof_2 s (fun y : κ → ℂ => fun b => y (p b) / y i) 30 := submoduleIntermediateField s
end

section
variable {F : ℕ → ℕ} (H : filterInProof_5 F) {T : subgroupInProof} {m : T.AlgebraicNumbersMatrixIntermediate} {n N R : ℕ} (a : subalgebraInProof_5 m n) {x ξ : T.X} {ε : T.F →+* ℂ} {g : T.G} {π : T.F →+* T.F}
  {U V κ : Type} [Fintype U] [Fintype V] [Fintype κ]
theorem rBound_26 (h : Fintype.card κ ≤ R) : contDiffAtEqFderiv ℂ (κ → ℂ) ≤ R := ((Fintype.card_prod κ Unit).trans (mul_one _)).trans_le h
theorem algebraMapNeZero (b : ContainsSpecialLinearImpl R) {k : ℕ} (h : k ≤ R) (i : ℕ) : mulIdentity (sAImpl ((monoMvPolynomial H.g b).factorialBoundIdentity i)) k 0 := ⟨h.trans ((monoMvPolynomial H.g b).up (Nat.zero_le i))⟩
theorem matrixEqN (b : ContainsSpecialLinearImpl R) (k i : ℕ) {j : ℕ} [mulIdentity (sAImpl ((monoMvPolynomial H.g b).factorialBoundIdentity 0)) k j] (l : j ≤ 9 := by decide) :
    mulIdentity (sAImpl ((monoMvPolynomial H.g b).factorialBoundIdentity (i + 1))) k 0 := ⟨((subgroupEquivEval (sAImpl ((monoMvPolynomial H.g b).factorialBoundIdentity 0)) k 9 l).trans (H.g.le R)).trans ((monoMvPolynomial H.g b).up (Nat.le_add_left 1 i))⟩
theorem polynomialMvPolynomial_3 {B : Subgroup T.G} (c : κ → AlgebraicNumbersImpl) {f : κ → T.F} {v : κ → ℂ} (h : ∀ i, Val B x (f i) (v i)) :
    Val B x (∑ i, algebraicNumbers_7 T (c i) * f i) ((fun i => (c i : ℂ)) ⬝ᵥ v) := algebraMapEqSum _ fun i => valInProof_10 (valAlgebraMap _) (h i)
include H in
open Classical in
theorem spec (h0 : modelInProof_2 m R) (gp : subgroupInProof_4 ξ ε) (hx : a.subalgebraInProof x) (pb : PbImpl g π) (idealSpan : ∀ x a c, Val ⊥ x (π a) c ↔ Val ⊥ (g • x) a c)
    {p : (m.κ → ℂ) → ℂ} (hp : addSubmonoidInProof ℂ R p) (isPrimeInProof_24 : ∀ x, T.ev x (m.J a.I) = p (inlEqPow m x)) (mvPolynomialBound_2 : MvPolynomialMatrixCondition ℂ R (inlEqPow m x))
    (r1 : SubmoduleMatrixCondition ℂ R (inlEqPow m ξ) (inlEqPow m ξ)) (coeffIffRange : SubmoduleMatrixCondition ℂ R (inlEqPow m ξ) (inlEqPow m (g • ξ))) (cUImpl : Fintype.card U ≤ R) (cVImpl : Fintype.card V ≤ R)
    (hCardLeR_2 : Fintype.card κ ≤ R) {j₀ : Matrix U V T.F} (pMemIdeal : ∀ u v, subringMvPolynomial_3 R m a (fun _ => True) (j₀ u v)) {k : κ → T.F}
    (rk : SubmoduleMatrixCondition ℂ R (inlEqPow m ξ) (ε ∘ k)) {C : Matrix U V ℂ → Prop} {Q : (submoduleInProof_28 n → Matrix U V ℂ) × (κ → ℂ) → Prop} (modularFormDiscriminant_2 : ElimCardValuationSubringCondition R C) (matrixLog_2 : ElimCardValuationSubringCondition R Q)
    (hC : ∀ v : Matrix U V ℂ, (∀ u i, Val ⊥ x (j₀ u i) (v u i)) → C v)
    (hQ : ∀ x (w : submoduleInProof_28 n → Matrix U V ℂ) k', (∀ o u i, Val ⊥ x (iSqEval π a.d o (j₀ u i)) (w o u i)) → (∀ i, Val ⊥ x (k i) (k' i)) → Q (w, k')) :
    ∃ j : Matrix U V T.F, (∃ v : Matrix U V ℂ, (∀ u i, Val m.Γ x (j u i) (v u i)) ∧ C v) ∧
      Q (fun o => (j.map (iSqEval π a.d o)).map ε, ε ∘ k) ∧ SubmoduleMatrixCondition ℂ (F^[17] R) (inlEqPow m ξ) (j.map ε) := by
  have b := h0.1
  have u0 := fun i => (monoMvPolynomial H.g b).up (Nat.zero_le i)
  have := fun i => H.coeffEqSign.sAImpl ((monoMvPolynomial H.g b).factorialBoundIdentity i)
  have := algebraMapNeZero H b h0.2.1
  have := algebraMapNeZero H b h0.2.2.2.1
  have := algebraMapNeZero H b h0.2.2.2.2.1
  have := algebraMapNeZero H b (a.hn.trans_le h0.2.2.2.1)
  have := algebraMapNeZero H b le_rfl
  have := algebraMapNeZero H b cUImpl
  have := algebraMapNeZero H b cVImpl
  have := algebraMapNeZero H b hCardLeR_2
  have powBoundInProof_57 := fun i => matrixEqN H b (Fintype.card (ProjectiveVarietiesCondition m.κ R (T.k * (T.n + 1) + 2))) i
  have isHomogeneousIdentity := have := matrixEqN H b (T.k * (T.n + 1) + 2) 0; isForm_7 (sAImpl ((monoMvPolynomial H.g b).factorialBoundIdentity (0 + 1))) (d := T.k * (T.n + 1) + 2) (a.I 0) hp
  obtain ⟨φ, v1, v2⟩ := algebraicNumbersIdentity_16 a hx R isPrimeInProof_24
  choose c hc using fun u i => v2 _ (pMemIdeal u i)
  have hSubalgebraEqOneSmul : a.subalgebraInProof ξ := one_smul T.G ξ ▸ subalgebraInProof_70 a gp.1 hx 1
  have q1Impl := isAlgClosedIsLocalRing H b 1 isHomogeneousIdentity (rBound_26 h0.2.1) (impAevalIff r1 (u0 _))
  have q2Impl := isAlgClosedIsLocalRing H b 1 isHomogeneousIdentity (rBound_26 h0.2.1) (impAevalIff coeffIffRange (u0 _))
  have axImpl := isAlgebraicInProof_13 H b 1 isHomogeneousIdentity fun j => AckLeAckLtAckRightTheory.subringMono (mvPolynomialBound_2 j) (u0 _)
  rw [← funext fun μ => cIdentity_3 (gp.2 _) (P.valInProof_2 (v1 ξ hSubalgebraEqOneSmul μ))] at q1Impl
  rw [← funext fun μ => cIdentity_3 (gp.2 _) ((idealSpan _ _ _).2 (P.valInProof_2 (v1 _ (subalgebraInProof_70 a gp.1 hx g) μ)))] at q2Impl
  generalize valuationStrictBound R (T.k * (T.n + 1) + 2) (a.I 0) p = mv at *
  obtain ⟨S, zMod_16, hBGtDep, mvPolynomialInProof_9⟩ := H.tendstoGtCoeff T m _ (modelInProof_7 h0 (u0 7)) ξ ε gp _ (Sum.elim (fun o : submoduleInProof_28 n × _ => iSqEval π a.d o.1 (φ o.2)) k)
    (((subgroupEquivEval (sAImpl ((monoMvPolynomial H.g b).factorialBoundIdentity (0 + 1))) _ 9).trans (relIntermediateField H b 1 9)).trans (monoMvPolynomial H.g b).up) (recInProof_5.2 (by
      rintro (⟨(_ | _) | i, μ⟩ | i)
      exacts [impAevalIff (recInProof_5.1 q1Impl μ) (monoMvPolynomial H.g b).up, impAevalIff (recInProof_5.1 q2Impl μ) (monoMvPolynomial H.g b).up, impAevalIff (H.fractionRingAlgebraMap T m _ (modelInProof_7 h0 (u0 _)) ξ ε gp n a i _ hSubalgebraEqOneSmul
        (recInProof_5.1 q1Impl μ)) ((monoMvPolynomial H.g b).succImpl 6).ge, impAevalIff (recInProof_5.1 rk i) (u0 _)]))
  have D := inlGt_16 (sAImpl ((monoMvPolynomial H.g b).factorialBoundIdentity (7 + 1))) (K.P.eqvAddSubmonoid modularFormDiscriminant_2 (u0 _)) (K.P.eqvAddSubmonoid matrixLog_2 (u0 _)) (K.P.eqvAddSubmonoid zMod_16 ((monoMvPolynomial H.g b).succImpl 7).ge)
  obtain ⟨y, ⟨y1Impl, y2⟩, ry⟩ := (H.wi _ _ _ ((sAImpl ((monoMvPolynomial H.g b).factorialBoundIdentity 8)).factorialBoundIdentity 30) (mulIdentity.submatrixIdentity D.c).le (mulIdentity.r D.c).le _ D.h () (mv (inlEqPow m x))
    (fun u i μ => (c u i μ : ℂ)) ⟨hC _ fun u i => hc u i ▸ polynomialMvPolynomial_3 _ fun μ => P.valInProof_2 (v1 x hx μ), fun v hvImpl => by
      obtain ⟨x', h⟩ := mvPolynomialInProof_9 v hvImpl
      refine hQ x' _ _ (fun o u i => ?_) fun i => h (.inr i)
      rw [hc, algebraicNumbersIdentity_14 a pb]
      exact polynomialMvPolynomial_3 _ fun μ => h (.inl (o, μ))⟩).1
  have ay : MvPolynomialMatrixCondition ℂ ((monoMvPolynomial H.g b).mvPolynomialInProof_3 (8 + 4)) y := fun j => AckLeAckLtAckRightTheory.subringMono (H.tendstoGtAtTop.1 _ _ _ ((sAImpl ((monoMvPolynomial H.g b).factorialBoundIdentity 8)).factorialBoundIdentity 32)
    ((mulIdentity.submatrixIdentity D.c).le.trans (AckLeAckLtAckRightTheory.monotoneInProof_5 (by omega) _)) ((mulIdentity.r D.c).le.trans (AckLeAckLtAckRightTheory.monotoneInProof_5 (by omega) _)) _ y
    (fun j => AckLeAckLtAckRightTheory.subringMono (axImpl j) (((monoMvPolynomial H.g b).up (j := 8)).trans (AckLeAckLtAckRightTheory.rBound_3 32 _))) ry j) (relIntermediateField H b 8 33)
  obtain ⟨c', rfl⟩ : ∃ c' : U → V → _ → AlgebraicNumbersImpl, y = fun u i μ => (c' u i μ : ℂ) := ⟨fun u i μ => ⟨y u i μ, mem_algebraicClosure_iff.2
    ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).1 ((ay (u, i, μ, ())).imp fun _ h => ⟨h.1, h.2.2.2⟩))⟩, rfl⟩
  have e : ∀ o, ((of fun u i => ∑ μ, algebraicNumbers_7 T (c' u i μ) * φ μ).map (iSqEval π a.d o)).map ε =
      of fun u i => (fun μ => (c' u i μ : ℂ)) ⬝ᵥ fun μ => ε (iSqEval π a.d o (φ μ)) := fun o => Matrix.ext fun u i =>
    (congrArg ε (algebraicNumbersIdentity_14 a pb o _ _)).trans (cIdentity_3 (gp.2 _) (polynomialMvPolynomial_3 _ fun _ => gp.2 _))
  refine ⟨_, ⟨_, fun u i => polynomialMvPolynomial_3 _ (v1 x hx), y1Impl⟩, funext e ▸ y2 _ hBGtDep, ?_⟩
  have : CsImpl ℂ (sAImpl ((monoMvPolynomial H.g b).factorialBoundIdentity (11 + 1))) (fun u i μ => (c' u i μ : ℂ)) 0 := ⟨ay⟩
  have := isAlgClosedIsLocalRing H b (11 + 1) (submoduleIntermediateField_3 _ fun u i μ => (c' u i μ : ℂ)) (rBound_26 h0.2.1) (impAevalIff q1Impl ((monoMvPolynomial H.g b).up (i := 1 + 5)))
  exact (congrArg _ (e (.inl false))).mpr this

theorem algebraMapIdentity_4 {I : toLexInProof U n N} {A : Type} [Field A] (i : T.F →+* A) {w : submoduleInProof_28 n → Matrix U (Fin N) T.F} {k : elimAddCases U n → T.F}
    {w' : submoduleInProof_28 n → Matrix U (Fin N) ℂ} {k' : elimAddCases U n → ℂ} (hw : ∀ o u i, Val ⊥ x (w o u i) (w' o u i)) (hk : ∀ i, Val ⊥ x (k i) (k' i))
    (d : ∀ b, ¬((w' (.inl b)).submatrix I.β id).det = 0)
    (h : (∀ b, ¬(((w (.inl b)).map i).submatrix I.β id).det = 0) → ∃ Γ e, rowInProof I (fun o => (w o).map i) (i ∘ k) Γ e) :
    (∃ Γ e, rowInProof I w' k' Γ e) ∧ ∃ (Γ : Fin n → FlipCondition N (subringInProof_95 T ⊥ x)) (e Z : FlipCondition N (subringInProof_95 T ⊥ x)),
      rowInProof I w k (fun i => (Γ i).map (↑)) (e.map (↑)) ∧ Z.map (↑) * (w (.inl false)).submatrix I.β id = 1 := by
  obtain ⟨w, rfl⟩ : ∃ w₀ : submoduleInProof_28 n → Matrix U (Fin N) (subringInProof_95 T ⊥ x), w = fun o => (w₀ o).map (subringInProof_95 T ⊥ x).subtype :=
    ⟨fun o u i => ⟨_, _, hw o u i⟩, rfl⟩
  obtain ⟨k, rfl⟩ : ∃ k₀ : elimAddCases U n → subringInProof_95 T ⊥ x, k = (subringInProof_95 T ⊥ x).subtype ∘ k₀ := ⟨fun i => ⟨_, _, hk i⟩, rfl⟩
  obtain rfl : w' = fun o => (w o).map (subringInProof_164 T ⊥ x) := funext fun o => Matrix.ext fun u i => cIdentity_3 (hw o u i) (valSubring _)
  obtain rfl : k' = subringInProof_164 T ⊥ x ∘ k := funext fun i => cIdentity_3 (hk i) (valSubring _)
  have u : ∀ b, IsUnit ((w (.inl b)).submatrix I.β id).det := fun b =>
    have z := ((subringInProof_164 T ⊥ x).map_det ((w (.inl b)).submatrix I.β id)).trans_ne (d b)
    .of_mul_eq_one ⟨_, _, valInProof_14 (valSubring _) z⟩ (Subtype.ext (mul_inv_cancel₀ fun e => z (by
      rw [show ((w (.inl b)).submatrix I.β id).det = 0 from Subtype.ext e, map_zero])))
  obtain ⟨Γ, e, E⟩ := transitionMapImpl (i.comp (subringInProof_95 T ⊥ x).subtype) (i.injective.comp Subtype.val_injective) u (h fun b =>
    ((i.comp (subringInProof_95 T ⊥ x).subtype).map_det ((w (.inl b)).submatrix I.β id)).symm.trans_ne ((u b).map _).ne_zero)
  exact ⟨⟨_, _, E.map _⟩, Γ, e, _, E.map (subringInProof_95 T ⊥ x).subtype, (Matrix.map_mul (f := (subringInProof_95 T ⊥ x).subtype)).symm.trans
    ((congrArg (·.map (subringInProof_95 T ⊥ x).subtype) (nonsing_inv_mul _ (u false))).trans (Matrix.map_one _ (map_zero _) (map_one _)))⟩
theorem valCast (h : a.subalgebraInProof x) (b : Fin n) : Val m.Γ x (a.t b) (inlEqPow m x (a.I (b.cast a.hn).succ) / inlEqPow m x (a.I 0)) :=
  have z := left_ne_zero_of_mul ((map_mul _ _ _).symm.trans_ne h)
  ⟨1, _, P.fMembership_2 _, _, P.fMembership_2 _, m.z1Impl _, m.z1Impl _, z, by rw [(a.ht b).1, div_mul_cancel₀ _ (valueNeZero_333 z)], div_mul_cancel₀ _ z⟩
theorem existsSubgroup_5 (h : GeneralPositionImpl ξ) : ∃ ε, subgroupInProof_4 ξ ε := by
  have l : ∀ f, f ∈ subringInProof_95 T ⊥ ξ := fun f => by
    obtain ⟨j, p, q, dp, dq, e⟩ := (T.rangeIff _).1 ⟨f, rfl⟩
    obtain rfl | z := eq_or_ne q 0
    · rw [map_zero, div_zero, map_eq_zero] at e
      exact e ▸ zero_mem _
    have y := (map_ne_zero_iff _ h).2 z
    exact ⟨_, j, p, fMemBot_2 _, q, fMemBot_2 _, dp, dq, y, by rw [e, div_mul_cancel₀ _ (valueNeZero_333 y)], div_mul_cancel₀ _ y⟩
  exact ⟨(subringInProof_164 T ⊥ ξ).comp ((RingHom.id _).codRestrict _ l), h, fun f => valSubring ⟨f, l f⟩⟩
theorem submoduleMonomial {A : Type} [CommRing A] (b : 1 ≤ R) (ν : κ →₀ ℕ) (z : ℤ) (l : ν.sum (fun _ => id) ≤ 1) (h : |z| ≤ 1) :
    matrixInProof_9 R (MvPolynomial.monomial ν (z : A)) := by
  classical
  have c : ∀ z : ℤ, |z| ≤ 1 → IsAlgebraicSubringCondition R (z : A) := fun z h => ⟨_, Polynomial.X_sub_C_ne_zero z,
    (Polynomial.natDegree_X_sub_C_le _).trans b, fun i => le_trans (by
      rcases i with _ | _ | i <;> simp [Polynomial.coeff_X, h, -eq_intCast]) (Nat.one_le_cast.2 b), by simp⟩
  refine ⟨((MvPolynomial.totalDegree_monomial_le _ _).trans l).trans b, fun ν' => ?_⟩
  rw [MvPolynomial.coeff_monomial]
  split_ifs
  exacts [c z h, Int.cast_zero (R := A) ▸ c 0 (by simp)]
theorem polynomialMonicXSubC (b : 1 ≤ R) (i : m.κ) : SubringMonoCondition m R (m.z i) := by
  refine ⟨_, Polynomial.monic_X_sub_C (m.z i), (Polynomial.natDegree_X_sub_C_le _).trans b, fun k => ?_, by simp⟩
  rcases k with _ | _ | k
  · refine ⟨_, submoduleMonomial b (.single i 1) (-1) (by simp) (by simp), ?_⟩
    rw [MvPolynomial.aeval_monomial, map_intCast]
    simp
  · refine ⟨_, submoduleMonomial b 0 1 (by simp) (by simp), ?_⟩
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_zero_index, map_intCast]
    simp
  · refine ⟨_, submoduleMonomial b 0 0 (by simp) (by simp), ?_⟩
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_zero_index, map_intCast]
    simp [Polynomial.coeff_X]
theorem submoduleIdentity_139 : ∀ w : List (Fin n), w.length ≤ 3 → ∀ b, ∃ u : submoduleInProof_6 n, derivMemW u = w ∧ u.2 = b
  | [], _, b => ⟨(![none, none, none], b), by simp [derivMemW], rfl⟩
  | [i], _, b => ⟨(![some i, none, none], b), by simp [derivMemW], rfl⟩
  | [i, j], _, b => ⟨(![some i, some j, none], b), by simp [derivMemW], rfl⟩
  | [i, j, k], _, b => ⟨(![some i, some j, some k], b), by simp [derivMemW], rfl⟩
  | _ :: _ :: _ :: _ :: _, h, _ => by simp only [List.length_cons] at h; omega
theorem matrixSubmoduleGt (b : Fin n) : derivMemW (fun _ => none, b) = [] := by simp [derivMemW]
theorem matrixNeZero {A : Type} [CommRing A] (Q : RangeIsAlgClosedCondition A N n) {j : Matrix (submoduleInProof_6 n) (Fin N) A} (z : ∀ b, Q.l b = j (fun _ => none, b))
    (h : ∀ i u u', derivMemW u' = i :: derivMemW u ∧ u'.2 = u.2 → (j * Q.Γ i + j.map (Q.d i)) u = j u') (u : submoduleInProof_6 n) : Q.supportMemIdeal (derivMemW u) u.2 = j u := by
  induction e : derivMemW u generalizing u with
  | nil =>
    refine (z _).trans (congrArg j (Prod.ext (funext fun i => ?_) rfl))
    cases q : u.1 i with
    | none => rfl
    | some k => exact absurd (e ▸ show k ∈ derivMemW u from List.mem_filterMap.2 ⟨some k, List.mem_ofFn.2 ⟨i, q⟩, rfl⟩) List.not_mem_nil
  | cons i w ih =>
    have l : (derivMemW u).length ≤ 3 := (List.length_filterMap_le _ _).trans_eq List.length_ofFn
    obtain ⟨u', rfl, p⟩ := submoduleIdentity_139 w (by rw [e, List.length_cons] at l; omega) u.2
    rw [← h i u' u ⟨e, p.symm⟩, ← p]
    exact (congrArg (fun r => Q.d i ∘ r + r ᵥ* Q.Γ i) (ih u' rfl)).trans (add_comm _ _)
theorem existsExpSym_5 {A : Type} [CommRing A] (σ : A →+* A) {Z B Γ : FlipCondition N A} (z : Z * B = 1) (b : B.map σ = B) (h : (B * Γ).map σ = B * Γ) :
    Γ.map σ = Γ := by
  rw [Matrix.map_mul, b] at h
  exact (IsUnit.of_mul_eq_one_right _ z).mul_left_cancel h
end
end PureShimuraBounds.C.J
