import P.TranscendenceValuations.AckermannDegreeBounds.UncurryTotalDegree
import P.TranscendenceValuations.AckermannDegreeBounds.CharZeroMvPolynomialCondition
import P.TranscendenceValuations.AckermannDegreeBounds.BindTotalDegreeLeOfDvdOfIsDomain
import P.TranscendenceValuations.AckermannDegreeBounds.MatroidMatroid
set_option autoImplicit false

namespace SmallPointsDescent.G
open MvPolynomial ValuationHeightToolkit FunctionFieldHeights UniformBoundedness EffectiveElimination EffectiveElimination.C Function
open ValuationHeightToolkit.SubSubmoduleCondition (ncardEqAlgebraMap aevalIff_15)
open ProjectiveDynamics.K (finrankLeMinpoly Top subringInProof_3 AlgebraicIndependentIntermediate)
open UniformBoundedness.LamMatrixCondition (mvPolynomialEqLam evalEqAeval_13 coeffEqAeval_5)
open UniformBoundedness.KillingFormToSubmoduleCondition (matrixInProof_44 evalIdentity_47)
attribute [local irreducible] iteratedTower
variable {M δ e n x r : ℕ} {p : Ideal (subringInProof_4 M AlgebraicClosureCarrier)} {S : ProjectivizationRepTheory.KillingFormToSubmoduleCondition.MvPolynomialIsHomogeneousMemRepData (M := M) affineHeightImpl δ e n} {Ω : Type} [Field Ω] [Algebra AlgebraicClosureCarrier Ω] {z : Fin (M + 1) → Ω}

def V (S : ProjectivizationRepTheory.KillingFormToSubmoduleCondition.MvPolynomialIsHomogeneousMemRepData (M := M) affineHeightImpl δ e n) (x : ℕ) : Set (subringInProof_4 M AlgebraicClosureCarrier) :=
  {P | ∃ e ≤ x, P.IsHomogeneous e ∧ ∀ a ∈ S.S, submoduleInProof_25 (matrixInProof_44 S.g) δ x a → eval a P = 0}
def affineHeightIdeal (S : ProjectivizationRepTheory.KillingFormToSubmoduleCondition.MvPolynomialIsHomogeneousMemRepData (M := M) affineHeightImpl δ e n) (x r : ℕ) : Set (Ideal (subringInProof_4 M AlgebraicClosureCarrier)) :=
  {p | p.IsPrime ∧ V S x ⊆ p ∧ ∃ u : Fin r → Fin (M + 1), ∀ P, rename u P ∈ p → P = 0}
theorem affineHeightIdeal.normLeSingle {x' : ℕ} (h : x ≤ x') : affineHeightIdeal S x' r ⊆ affineHeightIdeal S x r := fun _ a => ⟨a.1, fun _ ⟨e, b, c, d⟩ =>
  a.2.1 ⟨e, b.trans h, c, fun y u v => d y u (v.mono h)⟩, a.2.2⟩
theorem totalDegreeLeRename_2 : ProjectiveDynamics.K.TotalDegreeTopCondition (V S x) x := fun _ ⟨_, a, b, _⟩ => b.totalDegree_le.trans a
theorem aEqZero_3 {u : Fin r → Fin (M + 1)} : AlgebraicIndependentIntermediate (z ∘ u) ↔ ∀ P, rename u P ∈ colLeSpan AlgebraicClosureCarrier z → P = 0 :=
  algebraicIndependent_iff.trans (forall_congr' fun P => by rw [← aeval_rename]; rfl)
theorem subringIff_30 : colLeSpan AlgebraicClosureCarrier z ∈ affineHeightIdeal S x r ↔ subringInProof_3 (V S x) z ∧ (r : ℕ∞) ≤ finrankLeMinpoly AlgebraicClosureCarrier z := by
  refine (and_iff_right (RingHom.ker_isPrime _)).trans (and_congr Iff.rfl ⟨fun ⟨u, h⟩ => (ProjectiveDynamics.K.iffAlgebraicIndependentMatroidIndep.1 (aEqZero_3.2 h)).trans
    (Matroid.eRk_mono _ (Set.range_comp_subset_range _ _)), fun h => ?_⟩)
  obtain ⟨I, a, b, c⟩ := (Matroid.le_eRk_iff).1 h
  have := (Set.finite_of_encard_eq_coe c).to_subtype
  have ε : I ≃ Fin r := Finite.equivFinOfCardEq (by rw [Nat.card_coe_set_eq, Set.ncard_def, c]; rfl)
  choose u hu using fun i => a (ε.symm i).2
  exact ⟨u, aEqZero_3.1 (by
    rw [show z ∘ u = Subtype.val ∘ ε.symm from funext hu]
    exact AlgebraicIndependent.comp (AlgebraicIndependent.matroid_indep_iff.1 b) _ ε.symm.injective)⟩
theorem top (h : affineHeightIdeal S x (r + 1) = ∅) (m : colLeSpan AlgebraicClosureCarrier z ∈ affineHeightIdeal S x r) : Top (V S x) z := ⟨(subringIff_30.1 m).1, fun _ _ _ _ z' o _ =>
  le_trans (Order.le_of_lt_add_one (not_le.1 fun k => h.le (subringIff_30.2 ⟨o, by exact_mod_cast k⟩))) (subringIff_30.1 m).2⟩
theorem finrankEqSubmodule {c y : ℕ} (h : c ≤ Q.T 20 y) (h' : y ≤ 3 * x) : x ^ c ≤ T 6 x := cMFieldProperties 6 0 ((Le.subInProof_2 (xBound_2 _ _)).pow (.lamInProof_2 h
  ((((Le.mul Le.ackBound (Le.subInProof_2 (xBound_2 _ _))).lamInProof_2 h').add Le.ackBound).pow ((Le.mul (a := 1024) (b := 1024) Le.ackBound Le.ackBound).lamInProof_2 (by norm_num)))))
theorem logLeFinrank (l : M + 2 ≤ x) (h : affineHeightIdeal S x (r + 1) = ∅) : (affineHeightIdeal S x r).encard ≤ (T 6 x : ℕ) := by
  obtain ⟨c, b, g⟩ := ProjectiveDynamics.K.submoduleMatrix_10.mulGtImp (Fin (M + 1))
  obtain ⟨Ps, a, g, -⟩ := g x _ (by omega) (totalDegreeLeRename_2 (S := S))
  refine (Set.encard_le_encard (t := Ps) fun p m => ?_).trans ((Set.encard_coe_eq_coe_finsetCard _).trans_le
    (Nat.cast_le.2 (a.trans (finrankEqSubmodule b (by rw [Fintype.card_fin]; omega)))))
  obtain ⟨L, _, _, z, rfl, -⟩ := ncardEqAlgebraMap p m.1
  exact g L z (top h m)
theorem totalDegreeEqAeval_2 (l : M + 2 ≤ x) (t : Top (V S x) z) : ∃ ρ : subringInProof_4 M AlgebraicClosureCarrier, ρ.totalDegree ≤ T 6 x ∧ aeval z ρ ≠ 0 ∧
    ∀ (L : Type) [Field L] [Algebra AlgebraicClosureCarrier L] (w : Fin (M + 1) → L), subringInProof_3 (V S x) w → mvPolynomialEqLam w ρ ≠ 0 → ∀ P ∈ colLeSpan AlgebraicClosureCarrier z, mvPolynomialEqLam w P = 0 := by
  obtain ⟨c, b, g⟩ := ProjectiveDynamics.K.submoduleMatrix_10.addGtImp (Fin (M + 1))
  obtain ⟨ρ, a, g1, g2⟩ := g x _ Ω z (by omega) totalDegreeLeRename_2 t
  refine ⟨ρ, a.trans (finrankEqSubmodule b (by rw [Fintype.card_fin]; omega)), g1, fun L _ _ w o n P m => ?_⟩
  have k : P * ρ ∈ (Ideal.span (V S x)).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := AlgebraicClosureCarrier)]
    exact fun a h => (map_mul _ _ _).trans (mul_eq_zero.2 (or_iff_not_imp_right.2 fun n =>
      g2 a (fun q u => h q (Ideal.subset_span u)) n m))
  replace k := RingHom.mem_ker.1 ((RingHom.ker_isPrime (aeval (R := AlgebraicClosureCarrier) fun i => Polynomial.C (w i) * Polynomial.X)).radical_le_iff.2
    (Ideal.span_le.2 fun q u => by
      obtain ⟨_, -, v, -⟩ := id u
      exact (aevalEqPolynomial_10 w v).trans (by rw [o q u, map_zero, zero_mul])) k)
  rw [map_mul] at k
  exact (mul_eq_zero.1 k).resolve_right n
theorem aevalEqZero_206 {P : subringInProof_4 M AlgebraicClosureCarrier} (h : mvPolynomialEqLam z P = 0) : aeval z P = 0 := by
  simpa [h] using (evalEqAeval_13 (x := z) P 1).symm
theorem hom (l : M + 2 ≤ x) (t : Top (V S x) z) : Hom (colLeSpan AlgebraicClosureCarrier z) := fun P m j =>
  let ⟨_, _, a, b⟩ := totalDegreeEqAeval_2 l t
  (coeffEqAeval_5 P j).symm.trans (by rw [b Ω z t.1 (mt aevalEqZero_206 a) P m, Polynomial.coeff_zero])

variable (A : ProjectivizationRepTheory.KillingFormToSubmoduleCondition.MvPolynomialIsHomogeneousMemRepData (M := M) affineHeightImpl δ e n)
theorem mulEqZero (l : e ≤ x) {a : SmallPointsDescent.SubmoduleSubringCarrier M} (o : subringInProof_3 (V A x) a) (h : matrixInProof_44 A.g a = 0) : a = 0 := by_contra fun k =>
  let ⟨P, b, c, d⟩ := A.nd a k h
  d (o P ⟨e, l, b, fun y u _ => c y u⟩)
theorem push (two : 2 ≤ δ) (l : M + δ + e ≤ x) (h : affineHeightIdeal A x (r + 1) = ∅) (m : p ∈ affineHeightIdeal A (δ * x) r) :
    p.comap (bind₁ A.g) ∈ affineHeightIdeal A x r := by
  obtain ⟨L, _, _, z, rfl, -⟩ := ncardEqAlgebraMap p m.1
  have t := top h (affineHeightIdeal.normLeSingle (Nat.le_mul_of_pos_left _ (by omega)) m)
  rw [show (colLeSpan AlgebraicClosureCarrier z).comap (bind₁ A.g) = colLeSpan AlgebraicClosureCarrier (eNNRealIdentity A.g z) from Ideal.ext fun P => Eq.congr_left (aeval_bind₁ z A.g P)]
  refine subringIff_30.2 ⟨fun P ⟨d, a, b, c⟩ => (aeval_bind₁ z A.g P).symm.trans (m.2.1 ⟨_, Nat.mul_le_mul_left _ a, b.aeval _ A.hom,
    fun y u v => (evalIdentity_47 _ _ _).trans (c _ (A.mem y u).2.2 (v.next (by omega)))⟩), (subringIff_30.1 m).2.trans (ProjectiveDynamics.K.matroidERkMonoLe ?_)⟩
  obtain ⟨N, g, c⟩ := mvPolynomialMatrix.mvPolynomialMemIsHomogeneous (I := colLeSpan AlgebraicClosureCarrier z) (F := A.g) fun a o => mulEqZero A (by omega) fun q u => o (t.1 q u)
  rintro _ ⟨i, rfl⟩
  refine ProjectiveDynamics.K.closureIffIsAlgebraic.2 (ValuationHeightToolkit.SubSubmoduleCondition.isIntegralInProof_18 _ fun O o k => (O.valuation_le_one_iff _).1 ?_).isAlgebraic
  rcases eq_or_ne z 0 with rfl | z0
  · simp
  exact (mvPolynomialMatrix.valuationBound_41 O z i).trans ((pow_le_one_iff (by omega)).1 ((mvPolynomialMatrix.valuationEqOne_2 (hom (by omega) t) A.hom c O
    (fun _ _ _ => (O.valuation_le_one_iff _).2 (o _)) le_rfl z0).trans ((one_mul _).trans_le (Finset.sup_le fun j _ =>
      (O.valuation_le_one_iff _).2 (k _ (Algebra.subset_adjoin ⟨j, rfl⟩))))))
theorem mvPolynomialLeFinrank (l : M + 2 ≤ x) (l' : x ≤ n + 1) (h : affineHeightIdeal A x 2 = ∅) : n < T 6 x := by
  let w : Fin (n + 1) → Fin (M + 1) → RatFunc AlgebraicClosureCarrier := fun a => (RatFunc.X : RatFunc AlgebraicClosureCarrier) • (algebraMap AlgebraicClosureCarrier _ ∘ (A.u a).1)
  have ev : ∀ a {P : subringInProof_4 M AlgebraicClosureCarrier} {d}, P.IsHomogeneous d → (P ∈ colLeSpan AlgebraicClosureCarrier (w a) ↔ eval (A.u a).1 P = 0) := fun a P d u => by
    rw [aevalIff_15, FunctionFieldHeights.mvPolynomialIdentity_14 u, aeval_algebraMap_apply, mul_eq_zero, or_iff_right (pow_ne_zero _ RatFunc.X_ne_zero), map_eq_zero]
    rfl
  choose i hi using fun a => Function.ne_iff.1 (A.mem _ (A.u a).2).1
  have := (Set.encard_le_encard_of_injOn (s := Set.univ) (t := affineHeightIdeal A x 1) (f := fun a => colLeSpan AlgebraicClosureCarrier (w a)) (fun a _ => ⟨RingHom.ker_isPrime _,
    fun P ⟨d, _, b, c⟩ => (ev a b).2 (c _ (A.u a).2 (submoduleInProof_25.mono l' ((A.smImpl a).imp fun _ s => by exact_mod_cast s))),
    fun _ => i a, aEqZero_3.1 (algebraicIndependent_unique_type_iff.2 fun k =>
      RatFunc.transcendental_X (by
        have := k.mul (isAlgebraic_algebraMap ((A.u a).1 (i a))⁻¹)
        rwa [map_inv₀, show (w a ∘ fun _ : Fin 1 => i a) default = RatFunc.X * algebraMap AlgebraicClosureCarrier _ ((A.u a).1 (i a)) from rfl,
          mul_inv_cancel_right₀ ((map_ne_zero _).2 (hi a))] at this))⟩) fun a _ b _ k => A.inj a b ((A.u a).1 (i b) / (A.u b).1 (i b))
      (funext fun j => by
        have u := (isHomogeneous_C_mul_X ((A.u b).1 (i b)) j).sub (isHomogeneous_C_mul_X ((A.u b).1 j) (i b))
        have := (ev a u).1 (k.ge ((ev b u).2 (by simp [mul_comm])))
        simp only [map_sub, map_mul, eval_C, eval_X] at this
        rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff (hi b)]
        linear_combination this)).trans (logLeFinrank l h)
  rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin] at this
  exact Nat.cast_le.1 this
theorem isHomogeneousEqMatrix (l : ℕ) : ∃ g : Fin (M + 1) → subringInProof_4 M AlgebraicClosureCarrier, (∀ j, (g j).IsHomogeneous (δ ^ l)) ∧ matrixInProof_44 g = (matrixInProof_44 A.g)^[l] ∧
    ∀ p : Ideal (subringInProof_4 M AlgebraicClosureCarrier), (Ideal.comap (bind₁ A.g))^[l] p = p.comap (bind₁ g) := by
  induction l with
  | zero => exact ⟨X, fun j => by simpa using isHomogeneous_X AlgebraicClosureCarrier j, funext fun _ => funext fun j => eval_X j,
      fun p => Ideal.ext fun P => by simp⟩
  | succ l ih =>
    obtain ⟨g, a, b, c⟩ := ih
    refine ⟨fun j => bind₁ g (A.g j), fun j => (A.hom j).aeval g a, funext fun y => ?_, fun p => Ideal.ext fun P => ?_⟩
    · rw [iterate_succ_apply', ← b]
      exact funext fun j => evalIdentity_47 g y (A.g j)
    · rw [iterate_succ_apply', c]
      exact Iff.of_eq (congrArg (· ∈ p) (bind₁_bind₁ A.g g P))

theorem linearIndependentEqInl (cut : SubringContainsSpecialLinear) (two : 2 ≤ δ) (l : M + δ + e ≤ x) {G : ℕ} (hG : T 40 x ≤ G) (h : affineHeightIdeal A x (r + 2 + 1) = ∅)
    (ne : (affineHeightIdeal A (T 12 G) (r + 2)).Nonempty) : ∃ (κ δ' : ℕ) (D : IsSymmSubCondition M κ δ'), D.SubringLamCondition (T 40 x) G := by
  have x1 := xBound_2 40 x
  have submonoidInProof := hG.trans (xBound_2 9 G)
  have up : ∀ i, T 9 G ≤ δ ^ i * T 9 G := fun i => Nat.le_mul_of_pos_left _ (by positivity)
  have it : ∀ i j, ∀ p ∈ affineHeightIdeal A (δ ^ (j + i) * T 9 G) (r + 2), (Ideal.comap (bind₁ A.g))^[i] p ∈ affineHeightIdeal A (δ ^ j * T 9 G) (r + 2) ∧
      ∀ a : SmallPointsDescent.SubmoduleSubringCarrier M, p ≤ colLeSpan AlgebraicClosureCarrier a → (matrixInProof_44 A.g)^[i] a = 0 → a = 0 := fun i j => by
    induction i with
    | zero => exact fun _ m => ⟨m, fun _ _ => id⟩
    | succ i ih =>
      intro p m
      have := up (j + i)
      have := up (j + (i + 1))
      have k := ih _ (push A two (by omega) (Set.subset_eq_empty (affineHeightIdeal.normLeSingle (by omega)) h) (by rwa [← mul_assoc, ← pow_succ']))
      exact ⟨k.1, fun a o v => mulEqZero A (by omega) (fun q w => o (m.2.1 w)) (k.2 _ (fun P w => (evalIdentity_47 A.g a P).symm.trans (o w)) v)⟩
  obtain ⟨p, k, st, mvPolynomialInProof, k1Impl, valuationLtOne_3⟩ : ∃ p k, p ∈ affineHeightIdeal A (δ ^ (0 + k) * T 9 G) (r + 2) ∧ 0 < k ∧ k ≤ T 6 x ∧
      (Ideal.comap (bind₁ A.g))^[k] p = p := by
    obtain ⟨p, m⟩ := ne
    replace m : ∀ i j, j + i ≤ T 6 x → _ := fun i j a => (it i j p (affineHeightIdeal.normLeSingle (cMFieldProperties 3 9 (((Le.subInProof_2 (by omega)).pow
      (Le.subInProof_2 ((boxInProof a).trans submonoidInProof))).mul (Le.subInProof_2 le_rfl))) m)).1
    by_contra! c
    have q : ∀ a b : Fin (T 6 x + 1), (Ideal.comap (bind₁ A.g))^[a] p = (Ideal.comap (bind₁ A.g))^[b] p → a ≤ b := fun a b u =>
      not_lt.1 fun v => c _ (a - b) (m b _ (by omega)) (by omega) (by omega) (by
        rw [← iterate_add_apply, Nat.sub_add_cancel (by omega), u])
    have := (Set.encard_le_encard_of_injOn (s := Set.univ) (fun (a : Fin (T 6 x + 1)) _ => affineHeightIdeal.normLeSingle ((x1.trans submonoidInProof).trans (up 0))
      (m a 0 (by omega))) fun a _ b _ u => (q a b u).antisymm (q b a u.symm)).trans (logLeFinrank (by omega) h)
    rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin, Nat.cast_le] at this
    omega
  have nz := (it k 0 p st).2
  replace st := affineHeightIdeal.normLeSingle (up _) st
  have m := affineHeightIdeal.normLeSingle (x1.trans submonoidInProof) st
  obtain ⟨g, g1, g2, continuousLinearMapInProof⟩ := isHomogeneousEqMatrix A k
  obtain ⟨L, _, _, z, rfl, -⟩ := ncardEqAlgebraMap p m.1
  have t := top h m
  have derivationMvPolynomial : M + δ ^ k ≤ T 40 x := cMFieldProperties 3 6 ((Le.subInProof_2 (cardLeMinpoly 6)).add ((Le.subInProof_2 (cardLeMinpoly 6)).pow (Le.subInProof_2 k1Impl)))
  obtain ⟨u, hu⟩ := m.2.2
  obtain ⟨d, hd⟩ := Cardinal.lt_aleph0.1 (show Algebra.trdeg AlgebraicClosureCarrier (subringInProof_4 M AlgebraicClosureCarrier ⧸ colLeSpan AlgebraicClosureCarrier z) < _ from trdeg_lt_aleph0_of_finiteType)
  have d2 := AlgebraicIndependent.cardinalMk_le_trdeg (x := fun i => Ideal.Quotient.mkₐ AlgebraicClosureCarrier (colLeSpan AlgebraicClosureCarrier z) (X (u i)))
    (algebraicIndependent_iff.2 fun P a => hu P (Ideal.Quotient.eq_zero_iff_mem.1 (by
      rw [← comp_aeval_apply] at a; rw [rename_eq_aeval]; exact a)))
  rw [hd, Cardinal.mk_fin, Nat.cast_le] at d2
  have mp : ∀ P ∈ colLeSpan AlgebraicClosureCarrier z, bind₁ g P ∈ colLeSpan AlgebraicClosureCarrier z := fun P a => ((continuousLinearMapInProof _).symm.trans valuationLtOne_3).ge a
  rw [← g2] at nz
  refine ⟨d - 1, _, ⟨two.trans (Nat.le_self_pow mvPolynomialInProof.ne' δ), by omega, _, m.1, hom (by omega) t, by rw [hd, Nat.sub_add_cancel (by omega)],
    g, g1, mp, nz⟩, derivationMvPolynomial, fun a v => ?_, fun a ⟨a0, a1, a2, _⟩ => ⟨1, ?_⟩, fun H ⟨h1, j, j1Impl, h2⟩ => by_contra fun c => ?_⟩
  · obtain ⟨c, b, q⟩ := ProjectiveDynamics.K.submoduleMatrix_10.mulGtImp_2 (Fin (M + 1)) (Option (Fin (r + 2)))
    have r1 : r + 2 ≤ M + 1 := by simpa using Nat.cast_le.1 ((subringIff_30.1 m).2.trans (ProjectiveDynamics.K.cardBound_26 z))
    refine cut AlgebraicClosureCarrier L _ _ (T 6 x) (z ∘ u) z ⟨aEqZero_3.2 hu, by
      rw [Fintype.card_fin, Fintype.card_fin]; exact cMFieldProperties 1 0 ((Le.subInProof_2 (cardLeMinpoly 0)).add (Le.subInProof_2 (cardLeMinpoly 0))), fun i => ?_⟩ AlgebraicClosureCarrier a
      fun P w y => v P w (y.trans (leRflLtPowSelf 40 le_rfl))
    obtain ⟨χ, c1, c2, c3Impl⟩ := q x _ L z (fun o => X (o.elim i u)) (by omega) totalDegreeLeRename_2 t (fun _ => by rw [totalDegree_X]; omega) fun w =>
      h.le ⟨m.1, m.2.1, (fun o => o.elim i u) ∘ _root_.finSuccEquiv (r + 2), aEqZero_3.1 (by
        simp only [aeval_X] at w
        exact w.comp _ (_root_.finSuccEquiv (r + 2)).injective)⟩
    refine ⟨χ, c1, c2.trans (finrankEqSubmodule b (by simp only [Fintype.card_option, Fintype.card_fin]; omega)), ?_⟩
    rw [← c3Impl]
    exact congrArg (aeval · χ) (funext fun o => by cases o <;> simp)
  · rw [one_smul]
    refine ⟨fun v => a0 (nz a a1 v), fun P w => (aeval_bind₁ a g P).symm.trans (a1 (mp P w)), fun j => ?_, submoduleInProof_25.aevalIff⟩
    obtain ⟨p', p1, p2⟩ := KillingFormToSubmoduleCondition.evalIdentity_58 (g1 j)
    have := a1 (st.2.1 ⟨_, by omega, (g1 j).sub p1, fun y w _ => by
      rw [map_sub, (p2 y (A.mem y w).2.1).2 ((A.mem _ (g2 ▸ Set.MapsTo.iterate (fun y w => (A.mem y w).2.2) k w : matrixInProof_44 g y ∈ A.S)).2.1 j),
        sub_self]⟩)
    rw [aevalIff_15, map_sub, sub_eq_zero] at this
    exact (p2 a a2).1.imp fun q v => this.trans v
  obtain ⟨ρ, r1, r2, addBound⟩ := totalDegreeEqAeval_2 (by omega) t
  obtain ⟨i, i1Impl, i2Impl⟩ : ∃ i ∈ Finset.range (ρ.totalDegree + 1), aeval z (homogeneousComponent i ρ) ≠ 0 :=
    Finset.exists_ne_zero_of_sum_ne_zero (by rwa [← map_sum, sum_homogeneousComponent])
  refine (m.1.mem_or_mem (st.2.1 ⟨_, cMFieldProperties 1 0 ((Le.subInProof_2 (cardLeMinpoly 0 j1Impl)).add (Le.subInProof_2 (cardLeMinpoly 0 ((Finset.mem_range_succ_iff.1 i1Impl).trans
    ((boxInProof r1).trans hG))))), h2.mul (homogeneousComponent_isHomogeneous i ρ), fun a v v' => (map_mul _ _ _).trans
      (mul_eq_zero.2 (or_iff_not_imp_right.2 fun w => by_contra fun y => c ⟨a, ⟨(A.mem a v).1, fun P o => aevalEqZero_206 (addBound AlgebraicClosureCarrier a
        (fun _ ⟨_, _, _, s⟩ => s a v (v'.mono (x1.trans submonoidInProof))) (fun s => w ((coeffEqAeval_5 ρ i).symm.trans (by rw [s, Polynomial.coeff_zero]))) P o), (A.mem a v).2.1,
        ?_⟩, y⟩))⟩)).elim h1 i2Impl
  show submoduleInProof_25 (matrixInProof_44 g) _ G a
  rw [g2]
  exact (v'.mono (xBound_2 9 G)).isHomogeneousEqMatrix k

theorem polynomialIdentity (cut : SubringContainsSpecialLinear) : SubmoduleIsHomogeneousCondition := fun G _ le M δ e n k₀ two l factorialBound A => by_contra fun no => by
  have s2 : ∀ i x, x ≤ (monotoneAffineHeight G)^[i] x := fun i =>
    id_le_iterate_of_id_le (f := monotoneAffineHeight G) (fun x => (xBound_2 40 x).trans ((le _).trans (xBound_2 12 _))) i
  have step : ∀ x r, k₀ ≤ x → affineHeightIdeal A x (r + 2 + 1) = ∅ → affineHeightIdeal A (monotoneAffineHeight G x) (r + 2) = ∅ := fun x r a h =>
    Set.not_nonempty_iff_eq_empty.1 fun ne =>
      let ⟨κ, δ', D, o⟩ := linearIndependentEqInl A cut two (l.trans a) (le _) h ne
      no ⟨κ, δ', _, D, o⟩
  have : ∀ i r, i + r = M → affineHeightIdeal A ((monotoneAffineHeight G)^[i] k₀) (r + 2) = ∅ := fun i => by
    induction i with
    | zero =>
      refine fun r a => Set.eq_empty_of_forall_notMem fun p m => ?_
      obtain ⟨L, _, _, z, rfl, -⟩ := ncardEqAlgebraMap p m.1
      have := Nat.cast_le.1 ((subringIff_30.1 m).2.trans (ProjectiveDynamics.K.cardBound_26 z))
      rw [Fintype.card_fin] at this
      omega
    | succ i ih => exact fun r a => by rw [iterate_succ_apply']; exact step _ r (s2 _ _) (ih (r + 1) (by omega))
  have b := s2 M k₀
  have c : (monotoneAffineHeight G)^[M] k₀ ≤ (monotoneAffineHeight G)^[M + 2] k₀ := by rw [add_comm, iterate_add_apply]; exact s2 _ _
  exact (mvPolynomialLeFinrank A (by omega) ((c.trans ((xBound_2 9 _).trans factorialBound)).trans n.le_succ) (this M 0 rfl)).not_ge ((unfoldContainsSpecialLinearLe (by omega) c).trans factorialBound)

end SmallPointsDescent.G
