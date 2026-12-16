import P.MixedShimuraVarieties.MixedShimuraData.BijOnConnectedComponentIn
import P.PureShimuraVarieties.AdicGaloisImages.NoncommRingTwoSmul
import P.PureShimuraVarieties.GeneralPosition.GeneralPosition

set_option autoImplicit false
noncomputable section
namespace MixedShimura.Sc
section
open Set Filter Topology PureShimura PureShimura.MonodromyFramework
section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {Ω : Set E} (o : IsOpen Ω) (c : IsPreconnected Ω)
include o c
theorem starIdentity {f g : E → ℂ} (a : AnalyticOnNhd ℂ f Ω) (b : AnalyticOnNhd ℂ g Ω) (x : ∃ v ∈ Ω, f v ≠ 0) (y : ∃ v ∈ Ω, g v ≠ 0) :
    ∃ v ∈ Ω, f v * g v ≠ 0 := by
  obtain ⟨v, m, x⟩ := x
  obtain ⟨w, m', y⟩ := y
  by_contra n
  exact y (b.eqOn_zero_of_preconnected_of_eventuallyEq_zero c m (((o.eventually_mem m).and
    ((a v m).continuousAt.eventually_ne x)).mono fun u t => by_contra fun z => n ⟨u, t.1, mul_ne_zero t.2 z⟩) m')
theorem lNeCard {ι : Type} (s : Finset ι) {f : ι → E → ℂ} (ne : Ω.Nonempty) (a : ∀ i ∈ s, AnalyticOnNhd ℂ (f i) Ω)
    (x : ∀ i ∈ s, ∃ v ∈ Ω, f i v ≠ 0) : ∃ v ∈ Ω, ∏ i ∈ s, f i v ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ne.imp fun v m => ⟨m, by simp⟩
  | insert i s n ih =>
    rw [Finset.forall_mem_insert] at a x
    simpa only [Finset.prod_insert n] using
      starIdentity o c a.1 (fun v m => Finset.analyticAt_fun_prod s fun j t => a.2 j t v m) x.1 (ih a.2 x.2)
end
variable {A : Type} {R : Subalgebra ℂ (A → ℂ)} {O : Set A} {φ : A → ℂ}
theorem evalMemCard {d : Type} {a : A → d → ℂ} (h : ∀ i, (fun u => a u i) ∈ R) (P : MvPolynomial d ℂ) :
    (fun u => MvPolynomial.eval (a u) P) ∈ R := by
  induction P using MvPolynomial.induction_on with
  | C t => simp only [MvPolynomial.eval_C]; exact R.algebraMap_mem t
  | add P Q a b => simp only [map_add]; exact R.add_mem a b
  | mul_X P i a => simp only [map_mul, MvPolynomial.eval_X]; exact R.mul_mem a (h i)
def Q (R : Subalgebra ℂ (A → ℂ)) (O : Set A) : Subalgebra ℂ (A → ℂ) where
  carrier := {φ | ∃ d ∈ R, ∃ F ∈ R, ∀ x ∈ O, d x ≠ 0 ∧ φ x * d x = F x}
  mul_mem' := fun ⟨_, a, _, b, h⟩ ⟨_, a', _, b', h'⟩ => ⟨_, mul_mem a a', _, mul_mem b b', fun x m =>
    ⟨mul_ne_zero (h x m).1 (h' x m).1, by simp only [Pi.mul_apply, ← (h x m).2, ← (h' x m).2]; ring⟩⟩
  add_mem' := fun ⟨_, a, _, b, h⟩ ⟨_, a', _, b', h'⟩ => ⟨_, mul_mem a a', _, add_mem (mul_mem b a') (mul_mem b' a), fun x m =>
    ⟨mul_ne_zero (h x m).1 (h' x m).1, by simp only [Pi.mul_apply, Pi.add_apply, ← (h x m).2, ← (h' x m).2]; ring⟩⟩
  algebraMap_mem' := fun c => ⟨1, one_mem _, _, R.algebraMap_mem c, fun _ _ => ⟨one_ne_zero, mul_one _⟩⟩
theorem oneMemOneNeZeroMem (h : φ ∈ R) : φ ∈ Q R O := ⟨1, one_mem _, _, h, fun _ _ => ⟨one_ne_zero, mul_one _⟩⟩
theorem oneMemInvMulCancelMem (h : φ ∈ R) (n : ∀ x ∈ O, φ x ≠ 0) : (fun x => (φ x)⁻¹) ∈ Q R O :=
  ⟨_, h, 1, one_mem _, fun x m => ⟨n x m, inv_mul_cancel₀ (n x m)⟩⟩
theorem computableGtMapsToMem {φ' : A → ℂ} (h : φ ∈ Q R O) (e : ∀ x ∈ O, φ' x = φ x) : φ' ∈ Q R O :=
  let ⟨d, a, F, b, h⟩ := h; ⟨d, a, F, b, fun x m => e x m ▸ h x m⟩
theorem computableGt_116 {t : A → A} (h : φ ∈ Q R O) (r : ∀ F ∈ R, (fun x => F (t x)) ∈ R) (m : MapsTo t O O) : (fun x => φ (t x)) ∈ Q R O :=
  let ⟨d, a, F, b, h⟩ := h; ⟨_, r d a, _, r F b, fun _ u => h _ (m u)⟩

variable (subInProof_11 : AddSubgroupMatrixCondition_2) {G : MatrixMvPolynomialMatrixZeroLocus} {m : Type} [Fintype m] (U : IooCarrierCondition G m) {P : Ideal (MvPolynomial m ℂ)} (z : IsPrimeMvPolynomialCondition_2 U P)
  (c : IsPreconnected U.Ω) (ne : U.Ω.Nonempty)
include subInProof_11 z c ne
theorem mvPolynomialEqElim_3 {φ : submoduleInProof_9 G → ℂ} (a : AnalyticOnNhd ℂ φ U.Ω) (t : lamInProof U φ) {ι : Type} (s : Finset ι) {f : ι → submoduleInProof_9 G → ℂ}
    (b : ∀ i ∈ s, AnalyticOnNhd ℂ (f i) U.Ω) (h : ∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, ∃ i ∈ s, φ (submoduleInProof_13 γ v) = f i v) :
    ∃ P' : Ideal (MvPolynomial (Option m) ℂ), MvPolynomial.zeroLocus ℂ P' = (fun v o => Option.elim o (φ v) (U.x v)) '' U.Ω := by
  have mu : ∀ γ', ∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, submoduleInProof_13 (γ' * γ) v = submoduleInProof_13 γ' (submoduleInProof_13 γ v) := fun γ' γ u v m =>
    (((exactsSubmoduleIdentity G v).2 γ (U.arrGt_2 γ u v m)).2.2.2 γ').2
  let Λ : Subgroup (submoduleAddSubmonoid G) :=
    { carrier := {γ | γ ∈ U.Γ ∧ ∀ v ∈ U.Ω, φ (submoduleInProof_13 γ v) = φ v}
      one_mem' := ⟨one_mem _, fun v _ => congrArg φ (exactsSubmoduleIdentity G v).1⟩
      mul_mem' := fun x y => ⟨mul_mem x.1 y.1, fun v m => by rw [mu _ _ y.1 v m, x.2 _ (U.intermediateFieldAlgebraicNumbers _ y.1 v m).1, y.2 v m]⟩
      inv_mem' := fun x => ⟨inv_mem x.1, fun v m => by
        rw [← x.2 _ (U.intermediateFieldAlgebraicNumbers _ (inv_mem x.1) v m).1, ← mu _ _ (inv_mem x.1) v m, mul_inv_cancel, (exactsSubmoduleIdentity G v).1]⟩ }
  have k : ∀ γ : U.Γ, ∃ i : s, ∀ v ∈ U.Ω, φ (submoduleInProof_13 γ.1⁻¹ v) = f i v := fun γ => by_contra fun n => by
    obtain ⟨v, m, e⟩ := lNeCard U.isOpen c s (f := fun i v => φ (submoduleInProof_13 γ.1⁻¹ v) - f i v) ne (fun i u v m =>
      ((a _ (U.intermediateFieldAlgebraicNumbers _ (inv_mem γ.2) v m).1).comp ((exactsSubmoduleIdentity G v).2 _ (U.arrGt_2 _ (inv_mem γ.2) v m)).1).sub (b i u v m))
      fun i u => by_contra fun y => n ⟨⟨i, u⟩, fun v m => by_contra fun w => y ⟨v, m, sub_ne_zero.2 w⟩⟩
    obtain ⟨i, u, w⟩ := h _ (inv_mem γ.2) v m
    exact Finset.prod_ne_zero_iff.1 e i u (sub_eq_zero.2 w)
  choose k hk using k
  have : Finite (U.Γ ⧸ Λ.subgroupOf U.Γ) := .of_injective (fun q => k q.out) fun q q' (e : k _ = k _) =>
    (QuotientGroup.out_eq' q).symm.trans ((QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 <| show (q.out⁻¹ * q'.out).1 ∈ Λ from ⟨(q.out⁻¹ * q'.out).2, fun v m => by
      have s := (U.intermediateFieldAlgebraicNumbers _ q'.out.2 v m).1
      refine (congrArg φ (mu q.out.1⁻¹ _ q'.out.2 v m)).trans ?_
      rw [hk _ _ s, e, ← hk _ _ s, ← mu _ _ q'.out.2 v m, inv_mul_cancel, (exactsSubmoduleIdentity G v).1]⟩)).trans (QuotientGroup.out_eq' q'))
  obtain ⟨U', -, e1, e2, P', -, e3Impl⟩ := subInProof_11 G m U P Λ φ z c (fun _ u => u.1) Subgroup.finiteIndex_of_finite_quotient a (fun _ u => u.2) t
  exact ⟨P', by rw [e3Impl, e1, e2]⟩
theorem aevalEqRange {ν : submoduleInProof_9 G → A} {x : A → m → ℂ} (analyticAtGtPolynomial : ∀ F ∈ R, AnalyticOnNhd ℂ (fun v => F (ν v)) U.Ω) (no : MapsTo ν U.Ω O)
    (impMulDivCan : ∀ v ∈ U.Ω, U.x v = x (ν v)) (totalDegreeGt : ∀ i, (fun p => x p i) ∈ Q R O) (algebraMapIdentity_5 : φ ∈ Q R O) (t : lamInProof U fun v => φ (ν v))
    {ι : Type} (s : Finset ι) {f : ι → A → ℂ} (b : ∀ i ∈ s, f i ∈ Q R O)
    (h : ∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, ∃ i ∈ s, φ (ν (submoduleInProof_13 γ v)) = f i (ν v)) {q} (hq : q ∈ O)
    (n : ∀ v ∈ U.Ω, x (ν v) = x q → φ (ν v) ≠ φ q) :
    ∃ F ∈ R, F q ≠ 0 ∧ ∀ p ∈ O, ∀ v ∈ U.Ω, x p = x (ν v) → φ p = φ (ν v) → F p = 0 := by
  have aMembership : ∀ φ ∈ Q R O, AnalyticOnNhd ℂ (fun v => φ (ν v)) U.Ω := fun φ ⟨d, a, F, b, h⟩ v m =>
    ((analyticAtGtPolynomial F b v m).div (analyticAtGtPolynomial d a v m) (h _ (no m)).1).congr ((U.isOpen.eventually_mem m).mono fun w u =>
      (div_eq_iff (h _ (no u)).1).2 (h _ (no u)).2.symm)
  obtain ⟨P', e⟩ := mvPolynomialEqElim_3 subInProof_11 U z c ne (aMembership φ algebraMapIdentity_5) t s (fun i u => aMembership _ (b i u)) h
  obtain ⟨T, t1, t2⟩ : ∃ T ∈ P', MvPolynomial.eval (fun o => Option.elim o (φ q) (x q)) T ≠ 0 := by_contra fun y =>
    let ⟨v, m, w⟩ := e.subset (show (fun o => Option.elim o (φ q) (x q)) ∈ _ from fun T u => by_contra fun w => y ⟨T, u, w⟩)
    n v m ((impMulDivCan v m).symm.trans (funext fun i => congrFun w (some i))) (congrFun w none)
  obtain ⟨d, -, F, b, k⟩ := evalMemCard (R := Q R O) (a := fun p o => Option.elim o (φ p) (x p)) (Option.rec algebraMapIdentity_5 totalDegreeGt) T
  refine ⟨F, b, (k q hq).2 ▸ mul_ne_zero t2 (k q hq).1, fun p u v m e1 e2 => (k p u).2 ▸ mul_eq_zero_of_left ?_ _⟩
  simp only [e1, e2, ← impMulDivCan v m]
  exact e.ge ⟨v, m, rfl⟩ T t1
end

open Matrix Complex PureShimura PureShimura.L Set
variable {n : ℕ} {D : Datum n} {μ₀ μ μ' : MatrixMvPolynomialCondition n ℂ} {Γ Λ : Subgroup (memPts n)} {A W : Set (MatrixMvPolynomialCondition n ℂ)} {R : Subalgebra ℂ (MatrixMvPolynomialCondition n ℂ → ℂ)}
def rangeLeStar (Γ : Subgroup (memPts n)) (A : Set (MatrixMvPolynomialCondition n ℂ)) : Set (MatrixMvPolynomialCondition n ℂ) := {q | ∃ γ ∈ Γ, ∃ p ∈ A, q = idealIdentity ℂ γ *ᵥ p}
def SubmoduleMemPtsCondition (D : Datum n) (W : Set (MatrixMvPolynomialCondition n ℂ)) : Prop := ∀ s ∈ OptimalSubvarieties.submoduleInProof_88 ℂ (D.u : Set (MatrixMvPolynomialCondition n ℚ)), ∀ μ ∈ W, (1 + ad D.L ℂ s) *ᵥ μ ∈ W
theorem idealIdentityIdentity_12 (γ δ : memPts n) (μ : MatrixMvPolynomialCondition n ℂ) : idealIdentity ℂ (γ * δ) *ᵥ μ = idealIdentity ℂ γ *ᵥ idealIdentity ℂ δ *ᵥ μ := by rw [idealIdentityIdentity_2, mulVec_mulVec]
theorem existsIdealSpan_2 (μ : MatrixMvPolynomialCondition n ℂ) : idealIdentity ℂ (1 : memPts n) *ᵥ μ = μ := by rw [idealIdentityEqOne, one_mulVec]
theorem wInclusion_2 : W ⊆ rangeLeStar Γ W := fun p u => ⟨1, one_mem _, p, u, (existsIdealSpan_2 p).symm⟩
theorem subsetAntisymmEq : rangeLeStar Γ (rangeLeStar Γ W) = rangeLeStar Γ W := Subset.antisymm
  (fun _ ⟨γ, u, _, ⟨δ, v, p, w, e⟩, e'⟩ => ⟨γ * δ, mul_mem u v, p, w, by rw [idealIdentityIdentity_12, ← e, e']⟩) wInclusion_2
theorem eqvIdentity_2 (h : SubmoduleMemPtsCondition D W) : OptimalSubvarieties.isGaloisLeFinrank (Eqv D Γ) W = rangeLeStar Γ W := Subset.antisymm
  (fun _ ⟨p, u, γ, v, s, w, e⟩ => ⟨γ, v, _, h s w p u, e.trans (mulVec_mulVec _ _ _).symm⟩)
  fun _ ⟨γ, v, p, u, e⟩ => ⟨p, u, γ, v, 0, zero_mem _, by rw [valueEqZero, add_zero, mul_one, e]⟩
theorem submoduleSpanLe_2 : SubmoduleMemPtsCondition D.numberFieldEqOne W := fun s u μ m => by
  rwa [show s = 0 from (Submodule.span_le (p := ⊥)).2 (forall_mem_image.2 fun x v => by
    rw [show x = 0 from v]; exact funext fun _ => Rat.cast_zero) u, valueEqZero, add_zero, one_mulVec]
theorem eqvIffCast : Eqv D.numberFieldEqOne Γ μ μ' ↔ ∃ γ ∈ Γ, μ' = idealIdentity ℂ γ *ᵥ μ := by
  simpa [OptimalSubvarieties.isGaloisLeFinrank, rangeLeStar] using Set.ext_iff.1 (eqvIdentity_2 (Γ := Γ) (submoduleSpanLe_2 (D := D) (W := {μ}))) μ'
theorem idealIdentityMembership (a : DimCondition D μ₀ Γ) {γ} (u : γ ∈ Γ) (m : μ ∈ hermitianDomain D μ₀) : idealIdentity ℂ γ *ᵥ μ ∈ hermitianDomain D μ₀ :=
  (a.1 γ u).2.2.2.le ⟨μ, m, congrArg (· *ᵥ μ) (Matrix.ext fun _ _ => ofReal_intCast _)⟩
theorem submoduleZModEqAlg (a : DimCondition D μ₀ Γ) (a' : DimCondition D μ₀ Λ) (le : Λ ≤ Γ) :
    ∃ s : Finset (memPts n), (∀ t ∈ s, t ∈ Γ) ∧ ∀ γ ∈ Γ, ∃ t ∈ s, t * γ ∈ Λ := by
  obtain ⟨T, f, h⟩ := a'.2
  refine ⟨((f.preimage inv_injective.injOn).inter_of_left Γ).toFinset, fun t u => ((Finite.mem_toFinset _).1 u).2, fun γ u => ?_⟩
  obtain ⟨t, v, w⟩ := h γ (a.1 γ u)
  exact ⟨t⁻¹, (Finite.mem_toFinset _).2 ⟨by simpa using v, (Γ.mul_mem_cancel_right u).1 (le w)⟩, w⟩
def CutOutInWeightImpl (D : Datum n) (μ₀ : MatrixMvPolynomialCondition n ℂ) (R : Subalgebra ℂ (MatrixMvPolynomialCondition n ℂ → ℂ)) (W : Set (MatrixMvPolynomialCondition n ℂ)) : Prop := ∀ q ∈ hermitianDomain D μ₀, q ∉ W → ∃ F ∈ R, F q ≠ 0 ∧ ∀ p ∈ W, F p = 0
variable (D μ₀ Γ R) in
structure HasDerivAtCondition {G : MonodromyFramework.MatrixMvPolynomialMatrixZeroLocus} (ν : MonodromyFramework.submoduleInProof_9 G → MatrixMvPolynomialCondition n ℂ) {m : Type} [Fintype m] (U : MonodromyFramework.IooCarrierCondition G m) (O : Set (MatrixMvPolynomialCondition n ℂ)) (x : MatrixMvPolynomialCondition n ℂ → m → ℂ) : Prop where
  op : ∃ h ∈ R, O = {μ ∈ hermitianDomain D μ₀ | h μ ≠ 0}
  zc : (U.Ω.Nonempty → ∃ P, MonodromyFramework.IsPrimeMvPolynomialCondition_2 U P) ∧ IsPreconnected U.Ω ∧ U.Ω = G.X ∩ ν ⁻¹' O
  impMulDivCan : (∀ v ∈ U.Ω, U.x v = x (ν v)) ∧ ∀ i, (fun p => x p i) ∈ Q R O
  st : ∀ γ ∈ Γ, ∀ μ ∈ O, idealIdentity ℂ γ *ᵥ μ ∈ O ∧ x (idealIdentity ℂ γ *ᵥ μ) = x μ
  sep : ∀ v ∈ U.Ω, ∀ v' ∈ U.Ω, U.x v = U.x v' → ∃ γ ∈ Γ, ν v' = idealIdentity ℂ γ *ᵥ ν v
  primrecGtUnpair_2 : ∀ Λ ≤ Γ, ∀ F ∈ forms D.numberFieldEqOne μ₀ Λ, ∃ φ ∈ Q R O, (∀ μ ∈ O, φ μ = 0 ↔ F μ = 0) ∧
    (∀ γ ∈ Λ, ∀ μ ∈ hermitianDomain D μ₀, φ (idealIdentity ℂ γ *ᵥ μ) = φ μ) ∧ MonodromyFramework.lamInProof U fun v => φ (ν v)
variable (D μ₀ Γ A R) in
structure ConeCondition {G : MonodromyFramework.MatrixMvPolynomialMatrixZeroLocus} (ν : MonodromyFramework.submoduleInProof_9 G → MatrixMvPolynomialCondition n ℂ) : Prop where
  ar : DimCondition D μ₀ Γ
  im : Convex ℝ G.X ∧ ν '' G.X = A ∧ A ⊆ hermitianDomain D μ₀
  analyticAtGtPolynomial : ∀ F ∈ R, AnalyticOnNhd ℂ (fun v => F (ν v)) G.X
  cl : CutOutInWeightImpl D μ₀ R (rangeLeStar Γ A)
  ch : ∀ p ∈ A, ∃ (m : Type) (_ : Fintype m) (U : MonodromyFramework.IooCarrierCondition G m), ∃ O x, p ∈ O ∧ HasDerivAtCondition D μ₀ Γ R ν U O x
variable (c : ∀ γ ∈ Γ, ∀ F ∈ R, (fun μ => F (idealIdentity ℂ γ *ᵥ μ)) ∈ R)
include c
theorem up (a : DimCondition D μ₀ Γ) (a' : DimCondition D μ₀ Λ) (le : Λ ≤ Γ) (h : CutOutInWeightImpl D μ₀ R (rangeLeStar Λ A)) : CutOutInWeightImpl D μ₀ R (rangeLeStar Γ A) := fun q m y => by
  obtain ⟨s, s1, s2⟩ := submoduleZModEqAlg a a' le
  choose! F f1 f2 f3Impl using fun t (u : t ∈ s) => h _ (idealIdentityMembership a (s1 t u) m) fun ⟨l, v, p, w, e⟩ =>
    y ⟨t⁻¹ * l, mul_mem (inv_mem (s1 t u)) (le v), p, w, by rw [idealIdentityIdentity_12, ← e, ← idealIdentityIdentity_12, inv_mul_cancel, existsIdealSpan_2]⟩
  refine ⟨_, prod_mem fun t u => c t (s1 t u) _ (f1 t u), ?_, fun _ ⟨γ, u, p, w, e⟩ => ?_⟩ <;> rw [Finset.prod_apply]
  · exact Finset.prod_ne_zero_iff.2 f2
  · obtain ⟨t, v, z⟩ := s2 γ u
    exact Finset.prod_eq_zero v (f3Impl t v _ ⟨_, z, p, w, by rw [idealIdentityIdentity_12, e]⟩)
variable (subInProof_11 : AddSubgroupMatrixCondition_2) (psImpl : ClosedFormsCondition) (h₀ : μ₀ ∈ pts D) {G : MonodromyFramework.MatrixMvPolynomialMatrixZeroLocus} {ν : MonodromyFramework.submoduleInProof_9 G → MatrixMvPolynomialCondition n ℂ} (k : ConeCondition D μ₀ Γ A R ν)
include subInProof_11 psImpl h₀ k
theorem transitionMapImpl (a' : DimCondition D μ₀ Λ) (le : Λ ≤ Γ) : CutOutInWeightImpl D μ₀ R (rangeLeStar Λ A) := fun q m y => by
  by_cases z : q ∈ rangeLeStar Γ A
  swap
  · exact (k.cl q m z).imp fun F u => ⟨u.1, u.2.1, fun _ ⟨γ, v, w⟩ => u.2.2 _ ⟨γ, le v, w⟩⟩
  obtain ⟨γ₀, u₀, p, w₀, e₀⟩ := z
  obtain ⟨ι, _, U, O, x, evalIdentity_4, ⟨h, h1, oMembership⟩, ⟨z, cn, om⟩, impMulDivCan, st, sep, primrecGtUnpair_2⟩ := k.ch p w₀
  obtain ⟨s, s1, s2⟩ := submoduleZModEqAlg k.ar a' le
  replace s2 : ∀ γ ∈ Γ, ∃ t ∈ s, ∃ l ∈ Λ, ∀ μ, idealIdentity ℂ t *ᵥ μ = idealIdentity ℂ l *ᵥ idealIdentity ℂ γ *ᵥ μ := fun γ u =>
    let ⟨t, v, w⟩ := s2 _ (inv_mem u); ⟨t, v, _, w, fun μ => by rw [← idealIdentityIdentity_12, inv_mul_cancel_right]⟩
  obtain ⟨F, f1, f2, f3Impl⟩ := (psImpl n D.numberFieldEqOne μ₀ h₀ Λ a').2 q m ((fun t => idealIdentity ℂ t *ᵥ q) '' s ∩ {p | ¬ Eqv D.numberFieldEqOne Λ p q})
    (fun _ ⟨⟨t, u, e⟩, _⟩ => e ▸ idealIdentityMembership k.ar (s1 t u) m) ((s.finite_toSet.image _).inter_of_left _) fun ⟨_, u, v⟩ => u.2 v
  obtain ⟨φ, g1, g2, continuousLinearMapInProof, subgroupInProof_2⟩ := primrecGtUnpair_2 Λ le F f1
  have hAuxBnd : ∀ v ∈ U.Ω, ν v ∈ A := fun v u => k.im.2.1.le ⟨v, (om.le u).1, rfl⟩
  have powBoundInProof_14 : ∀ p ∈ A, p ∈ O → ∃ v ∈ U.Ω, ν v = p := fun p u o =>
    let ⟨v, a, b⟩ := k.im.2.1.ge u; ⟨v, om.ge ⟨a, b.symm.subst (motive := (· ∈ O)) o⟩, b⟩
  obtain ⟨v₀, m₀, rfl⟩ := powBoundInProof_14 p w₀ evalIdentity_4
  obtain ⟨P, z⟩ := z ⟨v₀, m₀⟩
  have elimInProof_9 := st _ u₀ _ evalIdentity_4
  rw [← e₀] at elimInProof_9
  obtain ⟨T, t1, t2, t3Impl⟩ := aevalEqRange subInProof_11 U z cn ⟨v₀, m₀⟩ (fun F u => (k.analyticAtGtPolynomial F u).mono fun _ v => (om.le v).1) (fun _ v => (om.le v).2) impMulDivCan.1 impMulDivCan.2 g1 subgroupInProof_2
    s (f := fun t μ => φ (idealIdentity ℂ t *ᵥ μ)) (fun t u => computableGt_116 g1 (c t (s1 t u)) fun μ o => (st t (s1 t u) μ o).1)
    (fun g u v o => by
      obtain ⟨γ, a, b⟩ := sep v o _ (U.intermediateFieldAlgebraicNumbers g u v o).1 (U.intermediateFieldAlgebraicNumbers g u v o).2.symm
      obtain ⟨t, i, l, j, e⟩ := s2 γ a
      exact ⟨t, i, by rw [b, e, continuousLinearMapInProof l j _ (idealIdentityMembership k.ar a (k.im.2.2 (hAuxBnd v o)))]⟩) elimInProof_9.1 fun v o e1 e2 => by
      obtain ⟨γ, a, b⟩ := sep v₀ m₀ v o (by rw [impMulDivCan.1 v o, impMulDivCan.1 v₀ m₀, e1, elimInProof_9.2])
      obtain ⟨t, i, l, j, e⟩ := s2 _ (mul_mem a (inv_mem u₀))
      replace e : idealIdentity ℂ t *ᵥ q = idealIdentity ℂ l *ᵥ ν v := by rw [e, e₀, ← idealIdentityIdentity_12 _ γ₀, inv_mul_cancel_right, b]
      refine f2 ((g2 q elimInProof_9.1).1 ?_)
      rw [← e2, ← continuousLinearMapInProof l j _ (k.im.2.2 (hAuxBnd v o)), ← e]
      refine (g2 _ (st t (s1 t i) q elimInProof_9.1).1).2 (f3Impl _ ⟨⟨t, i, rfl⟩, fun r => ?_⟩)
      obtain ⟨l', j', e'⟩ := eqvIffCast.1 r
      exact y ⟨l' * l, mul_mem j' j, _, hAuxBnd v o, by rw [idealIdentityIdentity_12, ← e, ← e']⟩
  refine ⟨_, mul_mem t1 h1, mul_ne_zero t2 (oMembership.le elimInProof_9.1).2, fun p' ⟨l, j, p, w, e⟩ => mul_eq_zero.2 (or_iff_not_imp_right.2 fun r => ?_)⟩
  have o' : p' ∈ O := oMembership.ge ⟨e ▸ idealIdentityMembership a' j (k.im.2.2 w), r⟩
  have o := (st _ (le (inv_mem j)) _ o').1
  rw [e, ← idealIdentityIdentity_12, inv_mul_cancel, existsIdealSpan_2] at o
  obtain ⟨v, m', rfl⟩ := powBoundInProof_14 p w o
  exact t3Impl _ o' v m' (e ▸ (st l (le j) _ o).2) (e ▸ continuousLinearMapInProof l j _ (k.im.2.2 w))
end MixedShimura.Sc
