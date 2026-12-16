import P.TranscendenceValuations.DualDerivationBases.RepSec
import P.TranscendenceValuations.DualDerivationBases.RecOneLeInvMul
set_option autoImplicit false

namespace ProjectivizationRepTheory.KillingFormToSubmoduleCondition
open UniformBoundedness.KillingFormToSubmoduleCondition MvPolynomial
structure MvPolynomialIsHomogeneousMemRepData {k : Type} [Field k] {M : ℕ} (H : (Fin (M + 1) → k) → ℝ) (δ e n : ℕ) where
  g : Fin (M + 1) → MvPolynomial (Fin (M + 1)) k
  hom : ∀ j, (g j).IsHomogeneous δ
  S : Set (Fin (M + 1) → k)
  mem : ∀ x ∈ S, x ≠ 0 ∧ (∀ j, ∃ q : ℚ, x j = q) ∧ matrixInProof_44 g x ∈ S
  nd : ∀ y, y ≠ 0 → matrixInProof_44 g y = 0 → ∃ P : MvPolynomial (Fin (M + 1)) k, P.IsHomogeneous e ∧ (∀ x ∈ S, eval x P = 0) ∧ eval y P ≠ 0
  u : Fin (n + 1) → S
  smImpl : ∀ a, subringInProof_5 H (matrixInProof_44 g) δ n (u a).1
  inj : ∀ a b (c : k), (u a).1 = c • (u b).1 → a = b
theorem existsNumberFieldMvPolynomial {k : Type} [Field k] [Algebra ℚ k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k] (N d : ℕ) : ∃ M, ∀ (δ n : ℕ) (K : Type) [Field K] [NumberField K] (F : Fin (N + 1) → MvPolynomial (Fin (N + 1)) K),
    (∀ j, (F j).IsHomogeneous δ) → (∀ x : Fin (N + 1) → AlgebraicClosure K, (∀ i, aeval x (F i) = 0) → x = 0) → Module.finrank ℚ K = d →
    ∀ (H : (Fin (M + 1) → k) → ℝ) (H' : (Fin (N + 1) → K) → ℝ), (∀ x, 0 ≤ H' x) → (∀ (e : Fin d → K →ₐ[ℚ] k)
      (L : ((Fin d → Fin (N + 1)) → k) → Fin (M + 1) → k), (∀ t, ModelEmbZetaZetaData 1 (L · t)) → ∃ C, ∀ x, H (L (evalEqSum fun s j => e s (x j))) ≤ (1 : ℕ) * H' x + C) →
    (n : ℕ∞) < {x : Projectivization K (Fin (N + 1) → K) | subringInProof_5 H' (matrixInProof_44 F) δ (1 * (n + 1)) x.rep}.encard → Nonempty (MvPolynomialIsHomogeneousMemRepData H δ (d + 1) n) := by
  obtain ⟨M, hM⟩ : ∃ M, Fintype.card (Fin d → Fin (N + 1) × Fin d) = M + 1 :=
    Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos_iff.2 ⟨fun s => (0, s)⟩).ne'
  refine ⟨M, fun δ n K _ _ F hF nd hd H H' H0 hH hn => ?_⟩
  obtain ⟨e, L, R, hL, hR, matrixInProof_72, rtImpl⟩ := imLmEqReLm (k := k) K hd (Fintype.equivFinOfCardEq hM)
  have s₀ : Fin d := ⟨0, hd ▸ Module.finrank_pos⟩
  let p : Fin d → Fin (N + 1) → MvPolynomial (Fin (N + 1)) k := fun s j => map (e s : K →+* k) (F j)
  have existsIsUnitFactorial_2 : ∀ s v, matrixInProof_44 (p s) v = 0 → v = 0 := fun s v h => by
    let := (e s : K →+* k).toAlgebra
    have : IsScalarTower ℚ K k := .of_algebraMap_eq fun a => ((e s).commutes a).symm
    have := Algebra.IsAlgebraic.tower_top (K := ℚ) (A := k) K
    let j : k →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
    refine funext fun i => (map_eq_zero j).1 (congrFun (nd (fun i => j (v i)) fun i => ?_) i)
    rw [← comp_aeval_apply, map_eq_zero, aeval_def, ← eval_map]
    exact congrFun h i
  have valuationLtOne_3 : ∀ s x j, eval (fun j => e s (x j)) (p s j) = e s (matrixInProof_44 F x j) := fun s x j =>
    (map_eval (e s : K →+* k) x (F j)).symm
  have e0 : ∀ s (x : Fin (N + 1) → K), x ≠ 0 → (fun j => e s (x j)) ≠ 0 := fun s x h a => h (funext fun j => (map_eq_zero (e s)).1 (congrFun a j))
  choose G hG hG' using fun J : Fin d → Fin (N + 1) => intermediateFieldIdentity (fun s => p s (J s)) fun s => (hF _).map _
  choose g hg hg' using fun t => ((hL t).comp (Φ := fun z J => G J z) hG).comp hR
  let T : (Fin (N + 1) → K) → (Fin d → Fin (N + 1)) → k := fun x => evalEqSum fun s j => e s (x j)
  have act : ∀ x, matrixInProof_44 g (L (T x)) = L (T (matrixInProof_44 F x)) := fun x => funext fun t => (hg' t _).trans (by
    simp only [matrixInProof_72, T, hG', valuationLtOne_3]; rfl)
  have Ls : ∀ (c : k) z, L (c • z) = c • L z := fun c z => funext fun t => ((hL t).smul c z).trans (by rw [pow_one]; rfl)
  have StarIdentityConstantCoeffCondition : Function.Injective L := Function.LeftInverse.injective matrixInProof_72
  have hLNonneg : L 0 = 0 := by simpa using Ls 0 0
  have sc : Function.Semiconj (fun x => L (T x)) (matrixInProof_44 F) (matrixInProof_44 g) := fun x => (act x).symm
  obtain ⟨t, ht, matrixInProof_26⟩ := Set.exists_subset_encard_eq (Order.add_one_le_of_lt hn)
  have aevalMemSubmodule_2 : t.Finite := Set.finite_of_encard_eq_coe (k := n + 1) matrixInProof_26
  have := aevalMemSubmodule_2.to_subtype
  have u : t ≃ Fin (n + 1) := Finite.equivFinOfCardEq (by rw [Nat.card_coe_set_eq, Set.ncard_def, matrixInProof_26]; rfl)
  refine ⟨⟨g, fun j => by simpa using hg j, (fun x => L (T x)) '' {x | x ≠ 0}, ?_, fun y y0Impl h => ?_,
    fun a => ⟨_, _, (u.symm a).1.rep_nonzero, rfl⟩, fun a => ?_, fun a b c h => ?_⟩⟩
  · rintro _ ⟨x, x0, rfl⟩
    refine ⟨fun a => valueNeZero_95 (e0 · x x0) (StarIdentityConstantCoeffCondition (a.trans hLNonneg.symm)), rtImpl x, _, fun a => e0 s₀ x x0 (existsIsUnitFactorial_2 s₀ _ (funext fun j => ?_)), sc x⟩
    exact (valuationLtOne_3 _ _ _).trans (by rw [a]; exact map_zero _)
  · by_cases c : y = L (R y)
    · rcases addNeZero_5 (z := R y) fun a => y0Impl (by rw [c, a, hLNonneg]) with ⟨c, v, c0, v0, a⟩ | ⟨φ, a, b, c⟩
      · refine absurd (funext fun J => ?_) (valueNeZero_95 (v := fun s => matrixInProof_44 (p s) (v s)) fun s a => v0 s (existsIsUnitFactorial_2 _ _ a))
        have : G J (R y) = 0 := congrFun (StarIdentityConstantCoeffCondition (((funext fun t => (hg' t y).symm).trans h).trans hLNonneg.symm)) J
        rw [a, (hG J).smul, hG'] at this
        exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ c0)
      · obtain ⟨P, a, a'⟩ := a.comp hR
        refine ⟨P, by simpa using a, ?_, by rwa [a']⟩
        rintro _ ⟨x, -, rfl⟩
        simp only [a', matrixInProof_72, T, b]
    · obtain ⟨t, c⟩ := Function.ne_iff.1 c
      obtain ⟨j, hj⟩ := Function.ne_iff.1 y0Impl
      obtain ⟨P, a, a'⟩ := (ModelEmbZetaZetaData.inlMemInr fun _ : Fin d => j).mul ((ModelEmbZetaZetaData.co t).intermediateFieldGt ((hL t).comp hR))
      refine ⟨P, a, ?_, by rw [a']; exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun _ _ => hj) (sub_ne_zero.2 c)⟩
      rintro _ ⟨x, -, rfl⟩
      simp only [a', matrixInProof_72, sub_self, mul_zero]
  · obtain ⟨C, hC⟩ := hH e L hL
    exact subringInProof_5.map H0 (Z := fun x y => y = L (T x)) (C := C) (by rintro x _ rfl; exact act x) (by rintro x _ rfl; exact hC x) rfl
      (ht (u.symm a).2)
  · refine u.symm.injective (Subtype.ext ?_)
    replace h : T (u.symm a).1.rep = c • T (u.symm b).1.rep := StarIdentityConstantCoeffCondition (h.trans (Ls _ _).symm)
    generalize (u.symm a).1 = x, (u.symm b).1 = y at h
    have c0 : c ≠ 0 := by
      rintro rfl
      exact valueNeZero_95 (e0 · _ x.rep_nonzero) (h.trans (zero_smul _ _))
    obtain ⟨i, hi⟩ := Function.ne_iff.1 y.rep_nonzero
    replace hi : y.rep i ≠ 0 := hi
    rw [← x.mk_rep, ← y.mk_rep, Projectivization.mk_eq_mk_iff']
    refine ⟨x.rep i / y.rep i, funext fun j => ?_⟩
    have a1 : T x.rep _ * _ = T x.rep _ * _ := updateEqMul_2 (fun s j => e s (x.rep j)) (fun _ => i) s₀ j
    have a2 : T y.rep _ * _ = T y.rep _ * _ := updateEqMul_2 (fun s j => e s (y.rep j)) (fun _ => i) s₀ j
    have a3 : T y.rep (fun _ => i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun s _ => (map_ne_zero (e s)).2 hi
    rw [h, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul] at a1
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, div_eq_iff hi]
    refine (e s₀).injective (mul_left_cancel₀ (mul_ne_zero c0 a3) ?_)
    simp only [map_mul, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    linear_combination e s₀ (y.rep i) * a1 - c * e s₀ (x.rep i) * a2

open Filter
variable {k Q I ι : Type} [Field k] [Field Q] (σ : UltrafilterRepSecRepData k Q I)
def Pt (H : (ι → k) → ℝ) (δ : ℕ) (f : I → ι → MvPolynomial ι k) (J : Ideal (MvPolynomial ι Q)) (x : ι → Q) : Prop := x ≠ 0 ∧ (∀ P ∈ J, eval x P = 0) ∧
  (∀ j, ∀ᶠ i in σ.U, ∃ q : ℚ, σ.rep (x j) i = q) ∧ ∀ l, ∀ᶠ i in σ.U, subringInProof_5 H (matrixInProof_44 (f i)) δ l fun j => σ.rep (x j) i
theorem existsMvPolynomialIdeal_2 [IsAlgClosed Q] [Algebra ℚ k] {M δ e : ℕ} (two : 2 ≤ δ) (n : I → ℕ) (hn : Tendsto n σ.U atTop)
    {H : (Fin (M + 1) → k) → ℝ} (H0 : ∀ x, 0 ≤ H x) (A : ∀ i, MvPolynomialIsHomogeneousMemRepData H δ e (n i)) :
    ∃ (δ κ : ℕ) (f : I → Fin (M + 1) → MvPolynomial (Fin (M + 1)) k) (F : Fin (M + 1) → MvPolynomial (Fin (M + 1)) Q)
      (J : Ideal (MvPolynomial (Fin (M + 1)) Q)), 2 ≤ δ ∧ (∀ i j, (f i j).IsHomogeneous δ) ∧
      (∀ j α, ∀ᶠ i in σ.U, σ.rep ((F j).coeff α) i = (f i j).coeff α) ∧ J.IsPrime ∧ (∀ P ∈ J, ∀ m, homogeneousComponent m P ∈ J) ∧
      (∀ P ∈ J, bind₁ F P ∈ J) ∧ (∀ x, (∀ P ∈ J, eval x P = 0) → matrixInProof_44 F x = 0 → x = 0) ∧ 0 < κ ∧
      Algebra.trdeg Q (MvPolynomial (Fin (M + 1)) Q ⧸ J) = (κ + 1 : ℕ) ∧ (∀ x, Pt σ H δ f J x → Pt σ H δ f J (matrixInProof_44 F x)) ∧
      ∀ (G : MvPolynomial (Fin (M + 1)) Q) e, G.IsHomogeneous e → G ∉ J → ∃ x, Pt σ H δ f J x ∧ eval x G ≠ 0 := by
  let r : (Fin (M + 1) → Q) → I → Fin (M + 1) → k := fun x i j => σ.rep (x j) i
  have lm : ∀ {e : ℕ} (f : I → Fin (M + 1) → MvPolynomial (Fin (M + 1)) k), (∀ i j, (f i j).IsHomogeneous e) → ∃ F : Fin (M + 1) → MvPolynomial (Fin (M + 1)) Q,
      (∀ j, (F j).IsHomogeneous e) ∧ (∀ j α, ∀ᶠ i in σ.U, σ.rep ((F j).coeff α) i = (f i j).coeff α) ∧
      ∀ x, ∀ᶠ i in σ.U, r (matrixInProof_44 F x) i = matrixInProof_44 (f i) (r x i) := fun f hf => by
    choose F a b c using fun j => σ.repEqEval (fun i => f i j) fun i => hf i j
    exact ⟨F, a, b, fun x => (eventually_all.2 fun j => c j x).mono fun i h => funext h⟩
  obtain ⟨F, hF, -, ev⟩ := lm (fun i => (A i).g) fun i => (A i).hom
  let S : Set (Fin (M + 1) → Q) := {x | ∀ l, ∀ᶠ i in σ.U, r x i ∈ (A i).S ∧ subringInProof_5 H (matrixInProof_44 (A i).g) δ l (r x i)}
  have S1 : ∀ {x}, x ∈ S → ∀ᶠ i in σ.U, r x i ∈ (A i).S := fun h => (h 0).mono fun _ a => a.1
  have st : ∀ x ∈ S, matrixInProof_44 F x ∈ S := fun x hx l => ((hx (δ * (l + 1))).and (ev x)).mono fun i a => by
    rw [a.2]
    exact ⟨((A i).mem _ a.1.1).2.2, a.1.2.next H0 two⟩
  have s0 : ∀ x ∈ S, x ≠ 0 := by
    rintro x hx rfl
    obtain ⟨i, a, b⟩ := ((S1 hx).and σ.repEqZero_2).exists
    exact ((A i).mem _ a).1 (funext fun _ => b)
  have nd : ∀ x, (∀ P ∈ valuationBound_4 S, eval x P = 0) → matrixInProof_44 F x = 0 → x = 0 := fun x hx h => by_contra fun x0 => by
    have : ∀ i, ∃ P : MvPolynomial (Fin (M + 1)) k, P.IsHomogeneous e ∧ (∀ y ∈ (A i).S, eval y P = 0) ∧
        (r x i ≠ 0 ∧ matrixInProof_44 (A i).g (r x i) = 0 → eval (r x i) P ≠ 0) := fun i => by
      by_cases c : r x i ≠ 0 ∧ matrixInProof_44 (A i).g (r x i) = 0
      · exact ((A i).nd _ c.1 c.2).imp fun P h => ⟨h.1, h.2.1, fun _ => h.2.2⟩
      · exact ⟨0, isHomogeneous_zero _ _ _, fun _ _ => map_zero _, fun a => absurd a c⟩
    choose p p1 p2 p3Impl using this
    obtain ⟨P, hP, -, ePImpl⟩ := σ.repEqEval p p1
    have z := hx P (pMemValuationBound hP fun y hy => by
      obtain ⟨i, a, b, c⟩ := (Eventually.and (S1 hy) ((ePImpl y).and (σ.repIff (eval y P)))).exists
      exact c.1 (b.trans (p2 i _ a)))
    obtain ⟨i, a, b, c, d⟩ := ((σ.algebraMapNeZero_4 x0).and ((ev x).and ((ePImpl x).and σ.repEqZero_2))).exists
    rw [h] at b
    rw [z] at c
    exact p3Impl i ⟨a, b.symm.trans (funext fun _ => d)⟩ (c.symm.trans d)
  have inf : ¬ IsAlgClosedMvPolynomialCondition_5 S := by
    rintro ⟨T, t, hT⟩
    let v : ℕ → ∀ i, Fin (n i + 1) := fun a i => ⟨min a (n i), by omega⟩
    obtain ⟨ξ, hξ⟩ : ∃ ξ : ℕ → Fin (M + 1) → Q, ∀ a, ∀ᶠ i in σ.U, r (ξ a) i = ((A i).u (v a i)).1 :=
      ⟨fun a j => σ.π fun i => ((A i).u (v a i)).1 j, fun a =>
        (eventually_all.2 fun j => σ.repIdentity_5 (f := fun i => ((A i).u (v a i)).1 j) rfl).mono fun i h => funext h⟩
    have mem : ∀ a, ξ a ∈ S := fun a l => ((hξ a).and (hn.eventually_ge_atTop l)).mono fun i h => by
      rw [h.1]
      exact ⟨((A i).u (v a i)).2, ((A i).smImpl _).mono H0 h.2⟩
    choose y hy c hc using fun a => hT _ (mem a)
    obtain ⟨a, b, l, q⟩ := t.exists_lt_map_eq_of_forall_mem hy
    have c0 : c b ≠ 0 := fun z => s0 _ (mem b) (by rw [hc b, z, zero_smul])
    have w : ∀ j, ξ a j = c a / c b * ξ b j := fun j => by
      rw [hc a, hc b, q, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc, div_mul_cancel₀ _ c0]
    obtain ⟨i, h1, h2, h3, h4⟩ := ((hξ a).and ((hξ b).and ((eventually_all.2 fun j => σ.repIdentity (c a / c b) (ξ b j)).and
      (hn.eventually_ge_atTop b)))).exists
    have : min a (n i) = min b (n i) := congrArg Fin.val ((A i).inj (v a i) (v b i) (σ.rep (c a / c b) i) (by
      rw [← h1, ← h2]
      exact funext fun j => (congrArg (σ.rep · i) (w j)).trans (h3 j)))
    omega
  obtain ⟨m, m0, S', sub, pr, st', inf'⟩ := aMemIntermediateField hF (by omega) st s0 nd inf
  obtain ⟨κ, padicAlgCl_21, zilberPinkConjectureEqToL⟩ := dim (fun x h => s0 x (sub h)) inf'
  choose f hf efImpl using fun i => iteratedDerivEqPolynomial (A i).hom m
  obtain ⟨F', hF', co, evalEqZero_5⟩ := lm f hf
  have it : ∀ m x, ∀ᶠ i in σ.U, r ((matrixInProof_44 F)^[m] x) i = (matrixInProof_44 (A i).g)^[m] (r x i) := fun m => by
    induction m with
    | zero => exact fun x => .of_forall fun _ => rfl
    | succ m ih => exact fun x => ((ih (matrixInProof_44 F x)).and (ev x)).mono fun i a => by rw [Function.iterate_succ_apply, Function.iterate_succ_apply, a.1, a.2]
  have relIndexNeZero : ∀ x y, (∀ᶠ i in σ.U, r x i = r y i) → x = y := fun x y h => funext fun j => σ.repIff_2.2 (h.mono fun i a => congrFun a j)
  have iooCarrier : matrixInProof_44 F' = (matrixInProof_44 F)^[m] := by
    refine funext fun x => relIndexNeZero _ _ ?_
    filter_upwards [evalEqZero_5 x, it m x] with i a b
    rw [efImpl i] at a
    exact a.trans b.symm
  have aEqZero_2 : ∀ m x, (∀ P ∈ valuationBound_4 S, eval x P = 0) → (matrixInProof_44 F)^[m] x = 0 → x = 0 := fun m => by
    induction m with
    | zero => exact fun _ _ h => h
    | succ m ih => exact fun x a h => nd x a (ih _ (fun P b => (evalIdentity_47 F x P).symm.trans (a _ (bindMemValuationBound hF st P b))) h)
  rw [← iooCarrier] at st'
  have mp := bindMemValuationBound hF' st'
  have hXIdentity_14 : ∀ x, (∀ P ∈ valuationBound_4 S', eval x P = 0) → matrixInProof_44 F' x = 0 → x = 0 := fun x a h =>
    aEqZero_2 m x (fun P b => a P (valuationBoundBound_5 sub b)) (iooCarrier ▸ h)
  refine ⟨δ ^ m, κ, f, F', valuationBound_4 S', two.trans (Nat.le_self_pow m0.ne' δ), hf, co, pr, homogeneousComponentMemValuation S', mp, hXIdentity_14, padicAlgCl_21, zilberPinkConjectureEqToL, ?_, ?_⟩
  · rintro x ⟨x0, on, rtImpl, pre⟩
    refine ⟨fun a => x0 (hXIdentity_14 x on a), fun P b => (evalIdentity_47 F' x P).symm.trans (on _ (mp P b)), fun j => ?_,
      fun l => ((pre (δ ^ m * (l + 1))).and (evalEqZero_5 x)).mono fun i a => ?_⟩
    · choose p p1 p2 using fun i => evalIdentity_58 (hf i j)
      obtain ⟨P, hP, -, ePImpl⟩ := σ.repEqEval p p1
      have z := on _ (pMemValuationBound ((hF' j).sub hP) fun y hy => by
        rw [map_sub, sub_eq_zero]
        refine σ.repIff_2.2 ((Eventually.and (S1 (sub hy)) (Eventually.and (S1 (sub (st' y hy))) ((evalEqZero_5 y).and (ePImpl y)))).mono fun i ⟨a, b, c, d⟩ => ?_)
        rw [c] at b
        exact (congrFun c j).trans (((p2 i _ ((A i).mem _ a).2.1).2 (((A i).mem _ b).2.1 j)).trans d.symm))
      rw [map_sub, sub_eq_zero] at z
      show ∀ᶠ i in σ.U, ∃ q : ℚ, σ.rep (eval x (F' j)) i = q
      rw [z]
      exact ((eventually_all.2 rtImpl).and (ePImpl x)).mono fun i a => a.2 ▸ (p2 i _ a.1).1
    · show subringInProof_5 H (matrixInProof_44 (f i)) (δ ^ m) l (r (matrixInProof_44 F' x) i)
      rw [a.2]
      exact a.1.next H0 (two.trans (Nat.le_self_pow m0.ne' δ))
  · refine fun G e h g => by_contra fun c => g (pMemValuationBound h fun x hx => by_contra fun a => c ⟨x, ⟨s0 x (sub hx), fun P b => evalEqZero_67 b hx,
      fun j => (S1 (sub hx)).mono fun i a => ((A i).mem _ a).2.1 j, fun l => (sub hx l).mono fun i a => ?_⟩, a⟩)
    show subringInProof_5 H (matrixInProof_44 (f i)) (δ ^ m) l (r x i)
    rw [efImpl i]
    exact a.2.isHomogeneousEqMatrix m

end ProjectivizationRepTheory.KillingFormToSubmoduleCondition
