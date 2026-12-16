import P.ShafarevichVarieties.ProjectiveImmersions.SourceFderiv
set_option autoImplicit false
noncomputable section
open MvPolynomial Filter Topology Set
open Matrix hiding vec
open scoped ContDiff ComplexOrder
open SmoothHypersurfaces SmoothHypersurfaces.Hodge
namespace ProjectiveVarieties.Hodge.IsCompactRangeMemNhdsProdIffTheory
theorem hsmImpl {N d : ℕ} {P : MvPolynomial (Fin N) ℂ} (h : P.IsHomogeneous d) (c : ℂ) (x : Fin N → ℂ) :
    eval (c • x) P = c ^ d * eval x P := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun α m => ?_
  have e : ∑ i, α i = d := by
    rw [← Finsupp.degree_eq_sum]
    exact by_contra fun n => mem_support_iff.1 m (h.coeff_eq_zero n)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, e]
  ring

theorem evalGt_6 {B : Type} [TopologicalSpace B] {N d : ℕ} {G : B → MvPolynomial (Fin N) ℂ} {s : B}
    (h : ∀ᶠ t in 𝓝 s, (G t).IsHomogeneous d) (c : ∀ α, ContinuousAt (fun t => (G t).coeff α) s) (x : Fin N → ℂ) :
    ContinuousAt (fun q : B × (Fin N → ℂ) => eval q.2 (G q.1)) (s, x) := by
  have : ContinuousAt (fun q : B × (Fin N → ℂ) => ∑ α ∈ (Finsupp.finite_of_degree_le (σ := Fin N) d).toFinset,
      (G q.1).coeff α * ∏ i, q.2 i ^ α i) (s, x) := tendsto_finsetSum _ fun α _ =>
    ((c α).comp_of_eq continuousAt_fst rfl).mul (Continuous.continuousAt (f := fun q : B × (Fin N → ℂ) => ∏ i, q.2 i ^ α i)
      (by fun_prop))
  refine this.congr ((continuousAt_fst.eventually (p := fun t => (G t).IsHomogeneous d) h).mono fun q k => ?_)
  refine ((eval_eq' _ _).trans (Finset.sum_subset (fun α m => ?_) fun α _ m => ?_)).symm
  · exact (Finite.mem_toFinset _).2 (le_of_eq (by_contra fun n => mem_support_iff.1 m (k.coeff_eq_zero n)))
  · rw [notMem_support_iff.1 m, zero_mul]

variable {n N k d : ℕ} {J : Type} {x x' z : E N}

theorem matrixNeInl (h : x ≠ 0) : matrixInProof x x ≠ 0 := fun e => h (dotProduct_star_self_eq_zero.1 e)
theorem matrixEqStar_8 (c : ℂ) (x y : E N) : matrixInProof (c • x) y = star c * matrixInProof x y := by rw [matrixInProof, star_smul, smul_dotProduct]; rfl
theorem matrixIdentity_1311 (c : ℂ) (x y : E N) : matrixInProof x (c • y) = c * matrixInProof x y := by rw [matrixInProof, dotProduct_smul]; rfl
theorem matrixIdentity_1296 (x x' y : E N) : matrixInProof (x + x') y = matrixInProof x y + matrixInProof x' y := by rw [matrixInProof, star_add, add_dotProduct]; rfl
theorem matrixIdentity_1342 (x y y' : E N) : matrixInProof x (y + y') = matrixInProof x y + matrixInProof x y' := by rw [matrixInProof, dotProduct_add]; rfl
theorem matrixIdentity_914 (x z : E N) : continuousLinearMapProj x *ᵥ z = (matrixInProof x z / matrixInProof x x) • x := by
  ext i
  show ∑ j, x i * star (x j) / matrixInProof x x * z j = (∑ j, star (x j) * z j) / matrixInProof x x * x i
  rw [Finset.sum_div, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring
theorem aevalNeIdeal (h : x' ≠ 0) (e : continuousLinearMapProj x' = continuousLinearMapProj x) : ∃ c : ℂ, c ≠ 0 ∧ x' = c • x := by
  have := matrixIdentity_914 x' x'
  rw [div_self (matrixNeInl h), one_smul, e, matrixIdentity_914] at this
  exact ⟨_, fun c => h (by rw [← this, c, zero_smul]), this.symm⟩
theorem matrixStarEq (h : x ≠ 0) {c : ℂ} (hc : c ≠ 0) : continuousLinearMapProj (c • x) = continuousLinearMapProj x := by
  ext i j
  have := matrixNeInl h
  have : star c ≠ 0 := star_ne_zero.2 hc
  show c * x i * star (c * x j) / matrixInProof (c • x) (c • x) = x i * star (x j) / matrixInProof x x
  rw [matrixEqStar_8, matrixIdentity_1311, star_mul']
  field_simp
theorem continuousAtGtMatrix_2 {T : Type} [TopologicalSpace T] {a b : T → E N} {q : T} (ha : ContinuousAt a q) (hb : ContinuousAt b q) :
    ContinuousAt (fun q => matrixInProof (a q) (b q)) q :=
  tendsto_finsetSum (f := fun j q => star (a q j) * b q j) Finset.univ fun j _ =>
    (continuousAt_pi.1 ha j).star.mul (continuousAt_pi.1 hb j)
def degreeOfEqMinpoly (x : E N) : Fin N → Fin N → ℂ := continuousLinearMapProj x
theorem continuousAtInProof_4 (h : x ≠ 0) : ContinuousAt degreeOfEqMinpoly x :=
  continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => ((continuous_apply i).continuousAt.mul
    (continuous_apply j).continuousAt.star).div (continuousAtGtMatrix_2 continuousAt_id continuousAt_id) (matrixNeInl h)
theorem contDiffAtGtMatrix_5 {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] {a b : T → E N} {q : T} (ha : ContDiffAt ℝ ∞ a q)
    (hb : ContDiffAt ℝ ∞ b q) : ContDiffAt ℝ ∞ (fun q => matrixInProof (a q) (b q)) q :=
  ContDiffAt.sum (f := fun j q => star (a q j) * b q j) (s := Finset.univ) fun j _ =>
    (Complex.conjCLE.contDiff.contDiffAt.comp q (contDiffAt_pi.1 ha j)).mul (contDiffAt_pi.1 hb j)
theorem matrixEqStar_4 (x z w w' : E N) (c : ℂ) : matrixInProof_140 x z (c • w + w') = star c * matrixInProof_140 x z w + matrixInProof_140 x z w' := by
  simp only [matrixInProof_140, matrixIdentity_1296, matrixEqStar_8]
  ring
theorem matrixEqZero_149 {p : E n → E N} {y : E n} (h : ∀ l, matrixInProof_140 x z (natAbsEqFactorial p y l) = 0) (u : E n) : matrixInProof_140 x z (fderiv ℂ p y u) = 0 := by
  rw [pi_eq_sum_univ' u, map_sum]
  refine Finset.sum_induction _ (fun w => matrixInProof_140 x z w = 0) (fun a b ha hb => ?_) (by simp [matrixInProof_140, matrixInProof]) fun l _ => ?_
  · rw [← one_smul ℂ a, matrixEqStar_4, ha, hb, mul_zero, add_zero]
  · have := matrixEqStar_4 x z (natAbsEqFactorial p y l) 0 (u l)
    rw [add_zero, h l, mul_zero, zero_add] at this
    rw [map_smul]
    exact this.trans (by simp [matrixInProof_140, matrixInProof])
theorem lam (x : E N) (W : Fin n → E N) : ∃ Λ : E N →L[ℂ] E n, ∀ z, (fun l => matrixInProof_140 x z (W l)) = Λ z :=
  ⟨LinearMap.toContinuousLinearMap ⟨⟨fun z l => matrixInProof_140 x z (W l), fun a b => funext fun l => by
    simp only [matrixInProof_140, matrixIdentity_1342, Pi.add_apply]; ring⟩, fun c a => funext fun l => by
    simp only [matrixInProof_140, matrixIdentity_1311, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring⟩, fun _ => rfl⟩

def ValuationSubmonoidCondition (G : J → addSubmonoidInProof N) (a b : Fin N → Fin N → ℂ) : Prop :=
  ∀ x z : E N, x ≠ 0 → z ≠ 0 → continuousLinearMapProj x = a → continuousLinearMapProj z = b → ∀ w, instLogDetMax G x w = 0 → matrixInProof_140 x z w = 0
theorem aevalIffArithmeticAction {G : J → addSubmonoidInProof N} (hom : ∀ j, (G j).IsHomogeneous d) (x0 : x ≠ 0) (z0 : z ≠ 0) :
    ValuationSubmonoidCondition G (continuousLinearMapProj x) (continuousLinearMapProj z) ↔ ∀ w, instLogDetMax G x w = 0 → matrixInProof_140 x z w = 0 := by
  refine ⟨fun h => h x z x0 z0 rfl rfl, fun h x' z' a b e e' w hw => ?_⟩
  obtain ⟨c, c0, rfl⟩ := aevalNeIdeal a e
  obtain ⟨c', -, rfl⟩ := aevalNeIdeal b e'
  have h1 := h w (funext fun j => by
    have := congrFun hw j
    simp only [instLogDetMax, hsmImpl (hom j).pderiv, mul_assoc, ← Finset.mul_sum] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ c0))
  have := matrixNeInl x0
  have : star c ≠ 0 := star_ne_zero.2 c0
  rw [← mul_zero (c' / (star c * c)), ← h1]
  simp only [matrixInProof_140, matrixEqStar_8, matrixIdentity_1311]
  field_simp

theorem detLog (fl : PosDefMatrixCondition) (logLeNatAbs : ContDiffAtDifferentiableAtCondition) {G : E k → J → addSubmonoidInProof N} {Ω D O l L P} (g : InrInlCondition_4 (n := n) G Ω D O l L P) {s : E k}
    (hom : ∀ j, (G s j).IsHomogeneous d) {y₀ : E n} (hy : y₀ ∈ D) (hs : s ∈ O) (im : AnalyticAtFderivCondition_2 (fun y => P (y, s)) y₀) :
    ∃ (D₁ : Set (E n × E k)) (D' : Set (E n)) (φ : E n × E k → E n), IsOpen D₁ ∧ D' ∈ 𝓝 y₀ ∧ (y₀, s) ∈ D₁ ∧ φ (y₀, s) = y₀ ∧
      ContDiffOn ℝ ∞ φ D₁ ∧ (∀ q ∈ D₁, DifferentiableAt ℂ (fun t => φ (q.1, t)) q.2 ∧
        0 < (fderiv ℝ (fun y => φ (y, q.2)) q.1).det ∧ φ q ∈ D') ∧
      (∀ q ∈ D₁ ∩ D ×ˢ O, ∀ y' ∈ D' ∩ D, ValuationSubmonoidCondition (G s) (continuousLinearMapProj (P (q.1, s))) (continuousLinearMapProj (P (y', q.2))) ↔ y' = φ q) ∧
      InjOn (fun q => (φ q, q.2)) D₁ ∧ 𝓝 (y₀, s) ≤ Filter.map (fun q => (φ q, q.2)) (𝓝 (y₀, s)) := by
  have ne : ∀ y ∈ D, ∀ t ∈ O, P (y, t) ≠ 0 := fun y a t b => (g.mem y a t b).1.1.1
  have boundRange := g.opensImpl.2.1.mem_nhds hy
  have ap : ∀ y ∈ D, AnalyticAt ℂ (fun y => P (y, s)) y := fun y a =>
    (g.analyticAtGtPolynomial (y, s) ⟨a, hs⟩).comp (f := fun y => (y, s)) (analyticAt_id.prod analyticAt_const)
  have matrixLog : ∀ x z : E N, x ≠ 0 → matrixInProof_140 x z x = 0 ∧ matrixInProof_140 x x z = 0 := fun x z h => by
    have := matrixNeInl h
    constructor <;> rw [matrixInProof_140] <;> field_simp <;> ring
  obtain ⟨D₁, D', φ, h1, h2, h3, h4, h5, h6Impl, h7⟩ := logLeNatAbs n k
    (fun q l => matrixInProof_140 (P (q.1, s)) (P (q.2.2, q.2.1)) (natAbsEqFactorial (fun y => P (y, s)) q.1 l)) y₀ s
    (mem_of_superset (prod_mem_nhds boundRange (prod_mem_nhds (g.opensImpl.2.2.mem_nhds hs) boundRange)) fun q hq => by
      have a2 := g.analyticAtGtPolynomial (q.2.2, q.2.1) ⟨hq.2.2, hq.2.1⟩
      constructor
      · have c1 : ContDiffAt ℝ ∞ (fun q : E n × E k × E n => P (q.1, s)) q :=
          ((ap _ hq.1).contDiffAt.restrict_scalars ℝ).comp q contDiffAt_fst
        have c2 : ContDiffAt ℝ ∞ (fun q : E n × E k × E n => P (q.2.2, q.2.1)) q :=
          (a2.contDiffAt.restrict_scalars ℝ).comp q (f := fun q : E n × E k × E n => (q.2.2, q.2.1)) (by fun_prop)
        refine contDiffAt_pi.2 fun l => ?_
        have c3Impl : ContDiffAt ℝ ∞ (fun q : E n × E k × E n => natAbsEqFactorial (fun y => P (y, s)) q.1 l) q :=
          (((ap _ hq.1).fderiv.contDiffAt.clm_apply contDiffAt_const).restrict_scalars ℝ).comp q contDiffAt_fst
        have i0 := matrixNeInl (ne _ hq.1 s hs)
        simp only [matrixInProof_140, div_eq_mul_inv]
        exact ((contDiffAtGtMatrix_5 c3Impl c2).mul ((contDiffAtGtMatrix_5 c1 c1).inv i0)).sub
          (((contDiffAtGtMatrix_5 c1 c2).mul (contDiffAtGtMatrix_5 c3Impl c1)).mul (((contDiffAtGtMatrix_5 c1 c1).pow 2).inv (pow_ne_zero 2 i0)))
      · obtain ⟨Λ, hΛ⟩ := lam (P (q.1, s)) (natAbsEqFactorial (fun y => P (y, s)) q.1)
        exact (Λ.differentiableAt.comp q.2 (a2.differentiableAt.comp q.2 (f := fun r : E k × E n => (r.2, r.1))
          (by fun_prop))).congr_of_eventuallyEq (Eventually.of_forall fun r => hΛ _))
    (mem_of_superset boundRange fun y a => funext fun l => (matrixLog _ _ (ne y a s hs)).2) (by
      obtain ⟨Λ, hΛ⟩ := lam (P (y₀, s)) (natAbsEqFactorial (fun y => P (y, s)) y₀)
      have hd : HasFDerivAt (fun y' l => matrixInProof_140 (P (y₀, s)) (P (y', s)) (natAbsEqFactorial (fun y => P (y, s)) y₀ l)) _ y₀ :=
        ((Λ.hasFDerivAt.comp y₀ im.1.differentiableAt.hasFDerivAt).restrictScalars ℝ).congr_of_eventuallyEq
          (Eventually.of_forall fun r => hΛ _)
      rw [hd.fderiv]
      refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
      have t := (fl n N _ (fun _ => 0) y₀ im).2.2.2.2.1
      have t1 := (t (-u)).2 fun v => by
        rw [map_neg, zero_sub, neg_neg]
        exact matrixEqZero_149 (congrFun ((hΛ _).trans hu)) v
      exact neg_eq_zero.1 (t1.symm.trans ((t 0).2 fun v => by simp [matrixInProof_140, matrixInProof])))
  refine ⟨D₁, D', φ, h1, h2.mem_nhds (h4 ▸ (h6Impl _ h3).2.2.1), h3, h4, h5, fun q a => ⟨(h6Impl q a).1, (h6Impl q a).2.1, (h6Impl q a).2.2.1⟩,
    fun q a y' b => ?_, h7⟩
  rw [aevalIffArithmeticAction hom (ne _ a.2.1 s hs) (ne _ b.2 _ a.2.2), ← (h6Impl q a.1).2.2.2 y' b.1]
  have m := (g.mem _ a.2.1 s hs).2.2.2
  refine ⟨fun h => funext fun l => h _ ((m _).2 ⟨0, Pi.single l 1, by rw [zero_smul, zero_add]; rfl⟩), fun h w hw => ?_⟩
  obtain ⟨c, u, rfl⟩ := (m w).1 hw
  rw [matrixEqStar_4, (matrixLog _ _ (ne _ a.2.1 s hs)).1, matrixEqZero_149 (congrFun h), mul_zero, add_zero]

theorem existsIdealWellFoundedGt {a b : ℕ} [Fintype J] {U : Set (E k)} {G : E k → J → addSubmonoidInProof N} (evalEqZero_3 : ProjectiveVarieties.AddSubmonoidIsOpenIsOpenAnalyticOn n d a b U G) {s : E k} (hs : s ∈ U)
    (A : Set (Fin N → Fin N → ℂ)) (hA : IsOpen A) (h : ∀ x ∈ coneImpl (G s), continuousLinearMapProj x ∈ A) : ∀ᶠ t in 𝓝 s, ∀ x ∈ coneImpl (G t), continuousLinearMapProj x ∈ A := by
  have instIsUltrametricDistMatrix := evalEqZero_3.isOpen.mem_nhds hs
  filter_upwards [instIsUltrametricDistMatrix, (isCompact_sphere (0 : E N) 1).eventually_forall_of_forall_eventually (x₀ := s)
    (P := fun t x => (∀ j, eval x (G t j) = 0) → continuousLinearMapProj x ∈ A) fun x hx => by
      have x0 : x ≠ 0 := Metric.ne_of_mem_sphere hx one_ne_zero
      by_cases c : ∀ j, eval x (G s j) = 0
      · exact (((continuousAtInProof_4 x0).comp_of_eq (continuousAt_snd (p := (s, x))) rfl).eventually (hA.mem_nhds (h x ⟨x0, c⟩))).mono
          fun _ k _ => k
      · obtain ⟨j, c⟩ := not_forall.1 c
        exact ((evalGt_6 (mem_of_superset instIsUltrametricDistMatrix fun t a => evalEqZero_3.form t a j) (fun α => (evalEqZero_3.holo j α s hs).continuousAt) x).eventually_ne c).mono
          fun _ k m => absurd (m j) k] with t nInProof_4 ht x hx
  have n0 := norm_ne_zero_iff.2 hx.1
  rw [← matrixStarEq hx.1 (inv_ne_zero (Complex.ofReal_ne_zero.2 n0))]
  exact ht _ (by simp [norm_smul, n0]) fun j => by rw [hsmImpl (evalEqZero_3.form t nInProof_4 j), hx.2 j, mul_zero]

section
theorem isomorphicImpl_2 {A B : Type} (ρ : A → B → Prop) (h : ∀ x, ∃! z, ρ x z) (h' : ∀ z, ∃! x, ρ x z) :
    ∃ e : A ≃ B, ∀ x z, ρ x z → e x = z := by
  choose f f1 f2 using h
  choose g g1 g2 using h'
  exact ⟨⟨f, g, fun x => (g2 _ _ (f1 x)).symm, fun z => (f2 _ _ (g1 z)).symm⟩, fun x z k => (f2 x z k).symm⟩

theorem pull {A B X : Type} {ε : A → X} {ε' : B → X} (i : Function.Injective ε') {ρ : X → X → Prop}
    (h : ∀ x ∈ range ε, ∃! z, z ∈ range ε' ∧ ρ x z) (x : A) : ∃! z, ρ (ε x) (ε' z) := by
  obtain ⟨_, ⟨⟨z, rfl⟩, k⟩, u⟩ := h _ ⟨x, rfl⟩
  exact ⟨z, k, fun z' k' => i (u _ ⟨⟨z', rfl⟩, k'⟩)⟩

variable {X B Y : Type} [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace Y]
theorem isOpenMemTarget {M : B → Set X} {R : X → X → Prop} {s : B} {y₀ : Y} {A : Set X} {f : X → Y} {D D' : Set Y} {O : Set B}
    {Q : Y × B → X} {D₁ : Set (Y × B)} {φ : Y × B → Y} (hA : IsOpen A) (hf : ContinuousOn f A) (hD : D ∈ 𝓝 y₀) (hO : O ∈ 𝓝 s)
    (hD' : D' ∈ 𝓝 y₀) (hPowBound_73 : D₁ ∈ 𝓝 (y₀, s)) (hQ : ContinuousAt Q (y₀, s)) (hφ : ContinuousAt φ (y₀, s)) (toOverBaseChange : φ (y₀, s) = y₀)
    (al : ∀ t ∈ O, ∀ a ∈ M t ∩ A, f a ∈ D ∧ Q (f a, t) = a) (be : ∀ t ∈ O, ∀ y ∈ D, Q (y, t) ∈ M t ∩ A ∧ f (Q (y, t)) = y)
    (rel : ∀ q ∈ D₁ ∩ D ×ˢ O, ∀ y' ∈ D' ∩ D, R (Q (q.1, s)) (Q (y', q.2)) ↔ y' = φ q) (inj : InjOn (fun q => (φ q, q.2)) D₁)
    (idealMembership_2 : 𝓝 (y₀, s) ≤ Filter.map (fun q => (φ q, q.2)) (𝓝 (y₀, s))) :
    (∃ A ∈ 𝓝 (Q (y₀, s)), ∀ᶠ t in 𝓝 s, ∀ x ∈ M s ∩ A, ∀ x' ∈ M s ∩ A, ∀ z ∈ M t ∩ A, ∀ z' ∈ M t ∩ A,
      R x z → R x' z' → (x = x' ↔ z = z')) ∧ ∀ A ∈ 𝓝 (Q (y₀, s)), ∃ A' ∈ 𝓝 (Q (y₀, s)), ∀ᶠ t in 𝓝 s,
    (∀ x ∈ M s ∩ A', ∃ z ∈ M t ∩ A, R x z) ∧ ∀ z ∈ M t ∩ A', ∃ x ∈ M s ∩ A, R x z := by
  have overSpec_2 := mem_of_mem_nhds hO
  obtain ⟨⟨-, a1⟩, a2⟩ := be s overSpec_2 y₀ (mem_of_mem_nhds hD)
  have nb : ∀ V ∈ 𝓝 y₀, A ∩ f ⁻¹' V ∈ 𝓝 (Q (y₀, s)) := fun V hV =>
    inter_mem (hA.mem_nhds a1) ((hf.continuousAt (hA.mem_nhds a1)).preimage_mem_nhds (a2.symm ▸ hV))
  refine ⟨?_, fun A₂ h₂ => ?_⟩
  · obtain ⟨V, hV, W, hW, sub⟩ := mem_nhds_prod_iff.1 hPowBound_73
    refine ⟨_, nb _ (inter_mem hV hD'), mem_of_superset (inter_mem hW hO) fun t ht => ?_⟩
    have k : ∀ x ∈ M s ∩ (A ∩ f ⁻¹' (V ∩ D')), ∀ z ∈ M t ∩ (A ∩ f ⁻¹' (V ∩ D')), R x z → f z = φ (f x, t) := fun x hx z hz r => by
      obtain ⟨x1, x2Impl⟩ := al s overSpec_2 x ⟨hx.1, hx.2.1⟩
      obtain ⟨z1Impl, z2Impl⟩ := al t ht.2 z ⟨hz.1, hz.2.1⟩
      exact (rel (f x, t) ⟨sub ⟨hx.2.2.1, ht.1⟩, x1, ht.2⟩ _ ⟨hz.2.2.2, z1Impl⟩).1 (by rwa [x2Impl, z2Impl])
    intro x hx x' hx' z hz z' hz' r r'
    refine ⟨fun e => ?_, fun e => ?_⟩
    · rw [← (al t ht.2 z ⟨hz.1, hz.2.1⟩).2, ← (al t ht.2 z' ⟨hz'.1, hz'.2.1⟩).2, k x hx z hz r, k x' hx' z' hz' r', e]
    · have := inj (x₁ := (f x, t)) (x₂ := (f x', t)) (sub ⟨hx.2.2.1, ht.1⟩) (sub ⟨hx'.2.2.1, ht.1⟩)
        (Prod.ext (by rw [← k x hx z hz r, ← k x' hx' z' hz' r', e] : φ (f x, t) = φ (f x', t)) rfl)
      rw [← (al s overSpec_2 x ⟨hx.1, hx.2.1⟩).2, ← (al s overSpec_2 x' ⟨hx'.1, hx'.2.1⟩).2, (Prod.mk.inj this).1]
  have t1 : Tendsto φ (𝓝 (y₀, s)) (𝓝 y₀) := by have := hφ.tendsto; rwa [toOverBaseChange] at this
  have E₁ : {q | q ∈ D₁ ∩ D ×ˢ O ∧ φ q ∈ D' ∩ D ∧ Q (φ q, q.2) ∈ A₂ ∧ Q (q.1, s) ∈ A₂} ∈ 𝓝 (y₀, s) :=
    inter_mem (inter_mem hPowBound_73 (prod_mem_nhds hD hO)) (inter_mem (t1 (inter_mem hD' hD)) (inter_mem
      ((hQ.tendsto.comp (t1.prodMk_nhds continuousAt_snd)) h₂) ((hQ.tendsto.comp (continuousAt_fst.prodMk_nhds tendsto_const_nhds)) h₂)))
  obtain ⟨V, hV, W, hW, sub⟩ := mem_nhds_prod_iff.1 (inter_mem E₁ (idealMembership_2 (image_mem_map E₁)))
  refine ⟨_, nb V hV, mem_of_superset hW fun t ht => ⟨fun x hx => ?_, fun z hz => ?_⟩⟩
  · obtain ⟨q1Impl, q2Impl, q3Impl, -⟩ := (sub (show (f x, t) ∈ V ×ˢ W from ⟨hx.2.2, ht⟩)).1
    exact ⟨_, ⟨(be t q1Impl.2.2 _ q2Impl.2).1.1, q3Impl⟩, by have := (rel _ q1Impl _ q2Impl).2 rfl; rwa [(al s overSpec_2 x ⟨hx.1, hx.2.1⟩).2] at this⟩
  · obtain ⟨⟨y, t'⟩, ⟨q1Impl, q2Impl, -, q4Impl⟩, e⟩ := (sub (show (f z, t) ∈ V ×ˢ W from ⟨hz.2.2, ht⟩)).2
    obtain rfl : t' = t := (Prod.ext_iff.1 e).2
    refine ⟨_, ⟨(be s overSpec_2 _ q1Impl.2.1).1.1, q4Impl⟩, ?_⟩
    have := (rel _ q1Impl _ q2Impl).2 rfl
    rwa [show φ (y, t') = f z from (Prod.ext_iff.1 e).1, (al t' q1Impl.2.2 z ⟨hz.1, hz.2.1⟩).2] at this

end

variable {a b : ℕ} [Fintype J] {U : Set (E k)} {G : E k → J → addSubmonoidInProof N} {Z : E k → submonoidInProof_2 n}
  {ε : ∀ t, (Z t).M → Fin N → Fin N → ℂ} {s : E k}

theorem existsMvPolynomialIdeal (fl : PosDefMatrixCondition) (ge : AddSubmonoidProjectiveVarieties) (gc : AddSubmonoidIsOpenCondition) (logLeNatAbs : ContDiffAtDifferentiableAtCondition) (evalEqZero_3 : ProjectiveVarieties.AddSubmonoidIsOpenIsOpenAnalyticOn n d a b U G)
    (pj : ∀ t ∈ U, AddSubmonoidFormIsHomogeneousData d (G t) (Z t) (ε t)) (hs : s ∈ U) (x : (Z s).M) :
    ((∃ A ∈ 𝓝 (ε s x), ∀ᶠ t in 𝓝 s, ∀ x ∈ range (ε s) ∩ A, ∀ x' ∈ range (ε s) ∩ A, ∀ z ∈ range (ε t) ∩ A, ∀ z' ∈ range (ε t) ∩ A,
      ValuationSubmonoidCondition (G s) x z → ValuationSubmonoidCondition (G s) x' z' → (x = x' ↔ z = z')) ∧ ∀ A ∈ 𝓝 (ε s x), ∃ A' ∈ 𝓝 (ε s x), ∀ᶠ t in 𝓝 s,
      (∀ x ∈ range (ε s) ∩ A', ∃ z ∈ range (ε t) ∩ A, ValuationSubmonoidCondition (G s) x z) ∧ ∀ z ∈ range (ε t) ∩ A', ∃ x ∈ range (ε s) ∩ A, ValuationSubmonoidCondition (G s) x z) ∧
    ∀ δ > (0 : ℝ), ∃ (D : Set (E n × E k)) (O : Set (E k)) (c₀ : EtaleCoordinates n (Z s).M) (c : ∀ t ∈ O, EtaleCoordinates n (Z t).M)
      (φ : E n × E k → E n) (P : E n × E k → E N), IsOpen D ∧ x ∈ c₀.source ∧ (c₀ x, s) ∈ D ∧ SourceChartAtCondition c₀ ∧ (∀ t h, SourceChartAtCondition (c t h)) ∧
      ContDiffOn ℝ ∞ φ D ∧ ∀ y t, (y, t) ∈ D → ∃ h : t ∈ O, (y ∈ c₀.target ∧ φ (y, t) ∈ (c t h).target ∧
        DifferentiableAt ℂ (fun t => φ (y, t)) t ∧ 0 < (fderiv ℝ (fun y => φ (y, t)) y).det) ∧
        (dist (ε s (c₀.symm y)) (ε t ((c t h).symm (φ (y, t)))) < δ ∧ ValuationSubmonoidCondition (G s) (ε s (c₀.symm y)) (ε t ((c t h).symm (φ (y, t))))) ∧
        IdealIndRenameBindData (G t) (ε t) (c t h) (fun y' => P (y', t)) ((c t h).symm (φ (y, t))) ∧ IdealIndRenameBindData (G s) (ε s) c₀ (fun y' => P (y', s)) (c₀.symm y) ∧
        AnalyticAt ℂ P (φ (y, t), t) ∧ (∀ᶠ q in 𝓝 (φ (y, t), t), P q ∈ coneImpl (G q.2)) ∧ matrixInProof (P (y, s)) (P (φ (y, t), t)) ≠ 0 := by
  obtain ⟨x₀, h₀, e₀⟩ := (pj s hs).lines.2.le ⟨x, rfl⟩
  obtain ⟨Ω, D, O, l, L, P, g, g1, overSpec_2, hEvalIdentity_4, g2⟩ := ge n N k d a b J U G evalEqZero_3 s hs x₀ h₀
  obtain ⟨subfieldInProof_31, submoduleZMod_12⟩ := g.gEqInl s overSpec_2 x₀ ⟨h₀, g1⟩ g2
  generalize L x₀ = y₀ at subfieldInProof_31 submoduleZMod_12
  obtain ⟨A, smulVecMul, f, cf, ch⟩ := gc n N k d J G Ω D O l L P g ⟨y₀, subfieldInProof_31⟩
  choose c c1 c2 c3Impl using fun t (h : t ∈ O) => ch t h (evalEqZero_3.form t (hEvalIdentity_4 h)) _ (ε t) (pj t (hEvalIdentity_4 h)).lines
  have subIsSymm : ∀ t h, ∀ y ∈ D, (c t h).symm y ∈ (c t h).source ∧ c t h ((c t h).symm y) = y ∧ ε t ((c t h).symm y) = degreeOfEqMinpoly (P (y, t)) :=
    fun t h y m => by
      have m' := (c1 t h).ge m
      have := (c3Impl t h _ ((c t h).map_target m')).2.1
      rw [(c t h).right_inv m'] at this
      exact ⟨(c t h).map_target m', (c t h).right_inv m', this⟩
  obtain ⟨s1, s2, s3Impl⟩ := subIsSymm s overSpec_2 y₀ subfieldInProof_31
  obtain rfl : x = (c s overSpec_2).symm y₀ := (pj s hs).lines.1.injective (e₀.symm.trans (by rw [s3Impl, submoduleZMod_12]; rfl))
  obtain ⟨D₁, D', φ, h1, h2, h3, h4, h5, h6Impl, h7, h8Impl, h9Impl⟩ := detLog fl logLeNatAbs g (evalEqZero_3.form s hs) subfieldInProof_31 overSpec_2
    (by have := (c3Impl s overSpec_2 _ s1).2.2.2.self_of_nhds.1; rwa [s2] at this)
  have boundRange := g.opensImpl.2.1.mem_nhds subfieldInProof_31
  have hEventuallyMemIdentity := g.opensImpl.2.2.mem_nhds overSpec_2
  have countablePolynomial := (g.analyticAtGtPolynomial (y₀, s) ⟨subfieldInProof_31, overSpec_2⟩).continuousAt
  have P0 : P (y₀, s) ≠ 0 := (g.mem y₀ subfieldInProof_31 s overSpec_2).1.1.1
  have countableAlgebraicNumbers : ContinuousAt (fun q => degreeOfEqMinpoly (P q)) (y₀, s) := (continuousAtInProof_4 P0).comp countablePolynomial
  have twoInProof_2 := h5.continuousOn.continuousAt (h1.mem_nhds h3)
  refine ⟨?_, fun δ δ0 => ?_⟩
  · rw [s3Impl]
    refine isOpenMemTarget (M := fun t => range (ε t)) (Q := fun q => degreeOfEqMinpoly (P q)) (A := A) (f := f) smulVecMul cf boundRange hEventuallyMemIdentity h2
      (h1.mem_nhds h3) countableAlgebraicNumbers twoInProof_2 h4 ?_ (fun t h y m => ?_) h7 h8Impl h9Impl
    · rintro t h _ ⟨⟨z, rfl⟩, m⟩
      have m' := (c2 t h).ge m
      obtain ⟨e1, e2, -⟩ := c3Impl t h z m'
      exact ⟨e1 ▸ (c1 t h).le ((c t h).map_source m'), (congrArg (fun y => continuousLinearMapProj (P (y, t))) e1).symm.trans e2.symm⟩
    · obtain ⟨t1, t2, t3Impl⟩ := subIsSymm t h y m
      exact ⟨⟨⟨_, t3Impl⟩, t3Impl ▸ (c2 t h).le t1⟩, (congrArg f t3Impl).symm.trans ((c3Impl t h _ t1).1.symm.trans t2)⟩
  have u1 : ContinuousAt (fun q : E n × E k => (q.1, s)) (y₀, s) := continuousAt_fst.prodMk continuousAt_const
  have primrecGtUnpair : ContinuousAt (fun q : E n × E k => (φ q, q.2)) (y₀, s) := twoInProof_2.prodMk continuousAt_snd
  have wittVector : (φ (y₀, s), s) = (y₀, s) := by rw [h4]
  have nb : {q | q ∈ D₁ ∩ D ×ˢ O ∧ φ q ∈ D ∧ dist (degreeOfEqMinpoly (P (q.1, s))) (degreeOfEqMinpoly (P (φ q, q.2))) < δ ∧
      matrixInProof (P (q.1, s)) (P (φ q, q.2)) ≠ 0} ∈ 𝓝 (y₀, s) :=
    inter_mem (inter_mem (h1.mem_nhds h3) (prod_mem_nhds boundRange hEventuallyMemIdentity)) (inter_mem (twoInProof_2.preimage_mem_nhds (h4.symm ▸ boundRange)) (inter_mem
      (((countableAlgebraicNumbers.comp_of_eq u1 rfl).dist (countableAlgebraicNumbers.comp_of_eq primrecGtUnpair wittVector)).eventually_lt_const (by simpa [h4] using δ0))
      ((continuousAtGtMatrix_2 (countablePolynomial.comp_of_eq u1 rfl) (countablePolynomial.comp_of_eq primrecGtUnpair wittVector)).eventually_ne (by simpa [h4] using matrixNeInl P0))))
  have hc := fun t h => ((pj t (hEvalIdentity_4 h)).differentiableAtGtTop (c t h)).2 fun x m => ⟨_, (c3Impl t h x m).2.2⟩
  refine ⟨_, O, c s overSpec_2, c, φ, P, isOpen_interior, s1, s2.symm ▸ mem_interior_iff_mem_nhds.2 nb, hc s overSpec_2, hc,
    h5.mono fun q m => (interior_subset m).1.1, fun y t m => ?_⟩
  obtain ⟨⟨q1Impl, q2Impl, q3Impl⟩, q4Impl, q5, q6⟩ := interior_subset m
  obtain ⟨t1, -, t3Impl⟩ := subIsSymm t q3Impl _ q4Impl
  obtain ⟨r1, -, addBound⟩ := subIsSymm s overSpec_2 y q2Impl
  refine ⟨q3Impl, ⟨(c1 s overSpec_2).ge q2Impl, (c1 t q3Impl).ge q4Impl, (h6Impl _ q1Impl).1, (h6Impl _ q1Impl).2.1⟩, ?_, (c3Impl t q3Impl _ t1).2.2, (c3Impl s overSpec_2 _ r1).2.2,
    g.analyticAtGtPolynomial _ ⟨q4Impl, q3Impl⟩, mem_of_superset ((g.opensImpl.2.1.prod g.opensImpl.2.2).mem_nhds ⟨q4Impl, q3Impl⟩) fun q m => (g.mem _ m.1 _ m.2).1.1, q6⟩
  rw [t3Impl, addBound]
  exact ⟨q5, (h7 _ ⟨q1Impl, q2Impl, q3Impl⟩ _ ⟨(h6Impl _ q1Impl).2.2, q4Impl⟩).2 rfl⟩
end ProjectiveVarieties.Hodge.IsCompactRangeMemNhdsProdIffTheory
namespace ProjectiveVarieties.Hodge

open IsCompactRangeMemNhdsProdIffTheory in
theorem keyIsOpenMap_2 : PosDefMatrixCondition → TopologicalSpaceAddSubmonoid → AddSubmonoidProjectiveVarieties → AddSubmonoidIsOpenCondition → ContDiffAtDifferentiableAtCondition → MetricSpaceTopologicalSpaceCondition → IsOpenSourceCondition_2 := by
  intro fl _ ge gc logLeNatAbs nb n N k d a b J _ U G Z ε evalEqZero_3 pj s hs
  classical
  have key := existsMvPolynomialIdeal fl ge gc logLeNatAbs evalEqZero_3 pj hs
  have instIsUltrametricDistMatrix := evalEqZero_3.isOpen.mem_nhds hs
  obtain ⟨δ, δ0, ev⟩ := nb (Fin N → Fin N → ℂ) (E k) (fun t => range (ε t)) (ValuationSubmonoidCondition (G s)) s
    (isCompact_range (pj s hs).lines.1.continuous) (fun A smulVecMul h => by
      filter_upwards [instIsUltrametricDistMatrix, existsIdealWellFoundedGt evalEqZero_3 hs A smulVecMul fun x m => h ((pj s hs).lines.2.ge ⟨x, m, rfl⟩)] with t nInProof_4 ht z m
      obtain ⟨x, m', rfl⟩ := (pj t nInProof_4).lines.2.le m
      exact ht x m') (by rintro _ ⟨x, rfl⟩; exact (key x).1)
  choose D O c₀ c φ P h1 h2 h3 h4 h5 h6Impl h7 using fun x => (key x).2 δ δ0
  have finrankEqProd : ∀ x₀ x t, x ∈ (c₀ x₀).source → (c₀ x₀ x, t) ∈ D x₀ →
      ∀ᶠ q : E k × (Z s).M in 𝓝 (t, x), q.2 ∈ (c₀ x₀).source ∧ (c₀ x₀ q.2, q.1) ∈ D x₀ := fun x₀ x t m m' =>
    (continuousAt_snd.eventually ((c₀ x₀).open_source.eventually_mem m)).and
      (((((c₀ x₀).continuousAt m).comp_of_eq (continuousAt_snd (p := (t, x))) rfl).prodMk continuousAt_fst).eventually
        ((h1 x₀).eventually_mem m'))
  obtain ⟨W, hW, hMulEqMono_2, toSubringMembership⟩ := mem_nhds_iff.1 (ev.and (((isCompact_univ (X := (Z s).M)).eventually_forall_of_forall_eventually
    (P := fun t x => ∃ x₀, x ∈ (c₀ x₀).source ∧ (c₀ x₀ x, t) ∈ D x₀)
      fun x _ => (finrankEqProd x x s (h2 x) (h3 x)).mono fun _ m => ⟨x, m⟩).and instIsUltrametricDistMatrix))
  choose e he using fun t : W => IsCompactRangeMemNhdsProdIffTheory.isomorphicImpl_2 _ (IsCompactRangeMemNhdsProdIffTheory.pull (pj t (hW t.2).2.2).lines.1.injective (hW t.2).1.1)
    (IsCompactRangeMemNhdsProdIffTheory.pull (ρ := fun z x => dist (α := Fin N → Fin N → ℂ) x z < δ ∧ ValuationSubmonoidCondition (G s) x z) (pj s hs).lines.1.injective (hW t.2).1.2)
  have addBound_2 : ∀ t, Continuous (e t) := fun t => continuous_iff_continuousAt.2 fun x => by
    obtain ⟨x₀, m, m'⟩ := (hW t.2).2.1 x trivial
    obtain ⟨ht, q, -⟩ := h7 x₀ _ _ m'
    have c1 : ContinuousAt (fun x => φ x₀ (c₀ x₀ x, t.1)) x := ((h6Impl x₀).continuousOn.continuousAt ((h1 x₀).mem_nhds m')).comp
      (f := fun x => (c₀ x₀ x, t.1)) (((c₀ x₀).continuousAt m).prodMk continuousAt_const)
    refine (((c x₀ t ht).continuousAt_symm q.2.1).comp (f := fun x => φ x₀ (c₀ x₀ x, t.1)) c1).congr
      (((Continuous.prodMk_right t.1).continuousAt.eventually (finrankEqProd x₀ x t m m')).mono fun x' r => ?_)
    obtain ⟨_, -, q, -⟩ := h7 x₀ _ _ r.2
    exact (he t _ _ q).symm.trans (congrArg (e t) ((c₀ x₀).left_inv r.1))
  refine ⟨W, hMulEqMono_2, toSubringMembership, fun t m => (hW m).2.2, fun t => (addBound_2 t).homeoOfEquivCompactToT2, fun x t rangeIdentity_4 => ?_⟩
  obtain ⟨x₀, m, m'⟩ := (hW rangeIdentity_4).2.1 x trivial
  refine ⟨D x₀ ∩ univ ×ˢ W, c₀ x₀, fun t => if h : t.1 ∈ O x₀ then c x₀ t h else chartAt (E n) (e t x), φ x₀, P x₀,
    ⟨(h1 x₀).inter (isOpen_univ.prod hMulEqMono_2), fun q r => (h7 x₀ _ _ r.1).elim fun _ v => ⟨v.1.1, r.2.2⟩, h4 x₀, fun t => ?_,
      (h6Impl x₀).mono inter_subset_left, fun q r => (h7 x₀ _ _ r.1).elim fun _ v => v.1.2.2.1,
      fun q r => (h7 x₀ _ _ r.1).elim fun _ v => v.1.2.2.2, fun t y r => ?_⟩, m, m', trivial, rangeIdentity_4⟩
  · split_ifs with h
    exacts [h5 x₀ t h, (Z t).differentiableAtGtTop _]
  · obtain ⟨ht, q1Impl, q2Impl, q3Impl⟩ := h7 x₀ _ _ r.1
    have q : (addBound_2 t).homeoOfEquivCompactToT2 ((c₀ x₀).symm y) = _ := he t _ _ q2Impl
    simp only [dif_pos ht, q]
    exact ⟨(c x₀ t ht).right_inv q1Impl.2.1, q3Impl⟩

end ProjectiveVarieties.Hodge
