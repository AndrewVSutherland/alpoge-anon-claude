import P.SiegelModularVarieties.UniformOptimalBounds.HImageDisjoint
import P.SiegelModularVarieties.UniformOptimalBounds.MvPolynomialEqAeval
import P.SiegelModularVarieties.ThetaSeriesAnalysis.P2Sym
import P.EllipticTranscendence.UnlikelyIntersections.ReplaceLeSelfPowMap
import P.EllipticTranscendence.UnlikelyIntersections.AwayLeadingCoeff
import P.EllipticTranscendence.UnlikelyIntersections.ElimInlMap
import P.EllipticTranscendence.UnlikelyIntersections.MvPowerSeriesCoeff
import P.EllipticTranscendence.PeriodLattices.ToFunConst

set_option autoImplicit false
noncomputable section
namespace SiegelOptimalBounds.U.SubringContainsSpecialLinear_4
open SiegelModularVarieties MvPolynomial Finset SubmoduleDimCondition.submoduleSubmodule_2
open DimFinrankCondition_2 (aevalLeMul)

variable {A κ L : Type} [Fintype κ] {Y : Set A} {θ : A → κ → ℂ} {𝒯 : Finset (Finset κ)} [Field L] [Algebra ℂ L] {n : ℕ}

omit [Fintype κ] in
theorem evalIff {Q : MvPolynomial κ ℂ} {k : ℕ} (hQ : Q.IsHomogeneous k) {y : κ → L} {u : L} (hu : u ≠ 0) :
    aeval (fun c => y c / u) Q = 0 ↔ aeval y Q = 0 := by
  simp only [div_eq_inv_mul]
  rw [SiegelOptimalBounds.X.aevalIdentity_33 hQ, mul_eq_zero_iff_left (pow_ne_zero _ (inv_ne_zero hu))]

omit [Fintype κ] in
theorem evalEqZero_31 {Q : MvPolynomial κ ℂ} {k : ℕ} (hQ : Q.IsHomogeneous k) (c₀ : κ) {W : Set A}
    (h : ∀ τ ∈ W, eval (θ τ) Q = 0) : Q ∈ F.existsDifferentiableOnMetric θ c₀ W := by
  rintro _ ⟨τ, hτ, rfl⟩
  exact (evalIff hQ hτ.2).2 (h τ hτ.1)

omit [Fintype κ] in
theorem gNeSpan {V W : Set A} (hV : F.ClosedImpl Y (F.isHomogeneousIdentity θ) V) (hW : F.ClosedImpl Y (F.isHomogeneousIdentity θ) W) (h : ∀ (Q : MvPolynomial κ ℂ) k,
    Q.IsHomogeneous k → (∀ τ ∈ V, eval (θ τ) Q = 0) → ∀ τ ∈ W, eval (θ τ) Q = 0) : W ⊆ V := by
  obtain ⟨T, h1, rfl⟩ := hV
  obtain ⟨T', -, rfl⟩ := hW
  refine fun τ hτ => ⟨hτ.1, fun f hf => ?_⟩
  obtain ⟨k, P, a, -, rfl⟩ := h1 hf
  exact h P k a (fun τ' b => b.2 _ hf) τ hτ

def mvPolynomialIsHomogeneous_2 (c₀ : κ) (f : MvPolynomial κ ℂ) : MvPolynomial κ ℂ :=
  ∑ k ∈ range (f.totalDegree + 1), X c₀ ^ (f.totalDegree + 1 - k) * homogeneousComponent k f

omit [Fintype κ] in
theorem isHomogeneousTotalDegree (c₀ : κ) (f : MvPolynomial κ ℂ) : (mvPolynomialIsHomogeneous_2 c₀ f).IsHomogeneous (f.totalDegree + 1) :=
  IsHomogeneous.sum _ _ _ fun k hk => by
    have := (isHomogeneous_X_pow (R := ℂ) c₀ (f.totalDegree + 1 - k)).mul (homogeneousComponent_isHomogeneous k f)
    rwa [Nat.sub_add_cancel (mem_range.1 hk).le] at this

omit [Fintype κ] in
theorem aevalIff_30 {c₀ : κ} (f : MvPolynomial κ ℂ) {y : κ → L} (h : y c₀ ≠ 0) :
    aeval y (mvPolynomialIsHomogeneous_2 c₀ f) = 0 ↔ aeval (fun c => y c / y c₀) f = 0 := by
  rw [← evalIff (isHomogeneousTotalDegree c₀ f) h, mvPolynomialIsHomogeneous_2, map_sum]
  simp only [map_mul, map_pow, aeval_X, div_self h, one_pow, one_mul]
  rw [← map_sum, sum_homogeneousComponent]

omit [Fintype κ] in
theorem evalEqZero_98 {c₀ : κ} {f : MvPolynomial κ ℂ} (h : f ∈ F.existsDifferentiableOnMetric θ c₀ Y) : ∀ τ ∈ Y, eval (θ τ) (mvPolynomialIsHomogeneous_2 c₀ f) = 0 := fun τ hτ => by
  by_cases u : θ τ c₀ = 0
  · rw [mvPolynomialIsHomogeneous_2, map_sum]
    exact sum_eq_zero fun k hk => by
      rw [map_mul, map_pow, eval_X, u, zero_pow (Nat.sub_ne_zero_of_lt (mem_range.1 hk)), zero_mul]
  · exact (aevalIff_30 f u).2 (h _ ⟨τ, ⟨hτ, u⟩, rfl⟩)

omit [Fintype κ] in
theorem prodMemMvPolynomial_2 (T : Finset κ) : (∏ i ∈ T, X i : MvPolynomial κ ℂ).IsHomogeneous (∑ _i ∈ T, 1) :=
  IsHomogeneous.prod _ _ _ fun i _ => isHomogeneous_X ℂ i

theorem chartImpl (fx : subgroupRingAut) (hM : F.ModelInProof Y θ 𝒯) {y : κ → L} {c₀ : κ} {T : Finset κ} (h0 : y c₀ ≠ 0) (hT : T ∈ 𝒯)
    (h1 : aeval y (∏ i ∈ T, X i : MvPolynomial κ ℂ) ≠ 0) {𝓔 : Set (MvPolynomial κ ℂ)}
    (h2 : ∀ x : κ → ℂ, (∀ f ∈ 𝓔, aeval x f = 0) → ∏ i ∈ T, x i ≠ 0 → ∃ τ ∈ Y, θ τ c₀ ≠ 0 ∧ F.totalDegreeEqAeval θ c₀ τ = x)
    (h3 : ∀ f ∈ 𝓔, aeval y (mvPolynomialIsHomogeneous_2 c₀ f) = 0) : ∃ V, F.Subvariety Y (F.isHomogeneousIdentity θ) V ∧ aevalLeMul ℂ y ≤ F.dim Y (F.isHomogeneousIdentity θ) V + 1 ∧
      ∀ (Q : MvPolynomial κ ℂ) k, Q.IsHomogeneous k → (aeval y Q = 0 ↔ ∀ τ ∈ V, eval (θ τ) Q = 0) := by
  obtain ⟨P, hP, p0⟩ : ∃ P : Ideal (MvPolynomial κ ℂ), (∀ G, G ∈ P ↔ aeval (fun c => y c / y c₀) G = 0) ∧ P.IsPrime :=
    ⟨RingHom.ker (aeval fun c => y c / y c₀), fun _ => Iff.rfl, RingHom.ker_isPrime _⟩
  have p1 : ∏ i ∈ T, X i ∉ P := fun h => h1 ((evalIff (prodMemMvPolynomial_2 T) h0).1 ((hP _).1 h))
  obtain ⟨v1, v2⟩ := (((fx.coeffX_3 A κ Y θ 𝒯 hM).2 c₀).2 P fun G g => (p0.mem_or_mem (p0.isRadical
    ((vanishingIdeal_zeroLocus_eq_radical (K := ℂ) P).le fun x hx => by
      rw [map_mul]
      refine mul_eq_zero.2 (or_iff_not_imp_left.2 fun u => ?_)
      obtain ⟨τ, a, b, rfl⟩ := h2 x (fun f hf => hx f ((hP f).2 ((aevalIff_30 f h0).1 (h3 f hf)))) (by simpa using u)
      exact g _ ⟨τ, ⟨a, b⟩, rfl⟩))).resolve_left p1).2 p0 ⟨T, hT, p1⟩
  refine ⟨_, v1, ?_, fun Q k hQ => ⟨fun h τ hτ => hτ.2 Q ((hP Q).2 ((evalIff hQ h0).2 h)) k hQ,
    fun h => (evalIff hQ h0).1 ((hP Q).1 (v2.le (evalEqZero_31 hQ c₀ h)))⟩⟩
  rw [(fx.coeffX_2 A κ Y θ 𝒯 hM).2 _ c₀ v1 (by_contra fun u => p0.ne_top ((Ideal.eq_top_iff_one _).2 (v2.le (by
    rintro _ ⟨τ, hτ, rfl⟩
    exact absurd ⟨τ, hτ⟩ u)))), v2]
  obtain ⟨I, -, i1Impl, i2Impl⟩ := ModularOptimalSubvarieties.R.valuationEqOne_4 (k := ℂ) fun c => y c / y c₀
  have a1 : I.card ≤ F.mulEqSum P := ((fx.submoduleMatrix_25 κ P p0).1 _).2 ⟨fun j => I.equivFin.symm j, fun R h => by
    have := (hP _).1 h
    rw [aeval_rename] at this
    exact (i1Impl.comp _ I.equivFin.symm.injective).eq_zero_of_aeval_eq_zero R this⟩
  refine (cardBound_32 y (fun o : Option I => o.elim (y c₀) fun i => y i / y c₀) fun c => ?_).trans (by simpa using a1)
  rw [← div_mul_cancel₀ (y c) h0]
  exact mul_mem (intermediateFieldBound_5 (Set.range_subset_iff.2 fun i => sSubsetIntermediateField _ (by exact ⟨some i, rfl⟩)) (intermediateFieldIffIsAlgebraic.2 (i2Impl c)))
    (sSubsetIntermediateField _ ⟨none, rfl⟩)

theorem dimBound {q : Ideal (MvPolynomial (Fin n) ℂ)} {x : Fin n → L} (h : q.IsPrime) (hq : ∀ G, aeval x G = 0 ↔ G ∈ q) :
    UnlikelyIntersections.trdegMvPolynomial q ≤ aevalLeMul ℂ x := by
  obtain ⟨S, _, g, g1, g2⟩ := UnlikelyIntersections.Z.CoeImPosOneCoeTheory.cardEqAlgebraicIndependent_2 q
  have := Fintype.ofFinite S
  rw [← g1, Nat.card_eq_fintype_card]
  refine cardBound_31 x g (algebraicIndependent_iff.2 fun G z => g2.eq_zero_of_aeval_eq_zero G ?_)
  have h := comp_aeval_apply X (Ideal.Quotient.mkₐ ℂ q) (rename g G)
  rw [aeval_X_left_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.2
    ((hq _).1 ((aeval_rename g x G).trans z)), aeval_rename] at h
  exact h.symm

def SrcCompatAevalIffTgtData (θ : A → κ → ℂ) (e : κ ≃ Fin n) (q : Ideal (MvPolynomial (Fin n) ℂ)) (W : Set A) : Prop :=
  ∀ (Q : MvPolynomial κ ℂ) k, Q.IsHomogeneous k → (rename e Q ∈ q ↔ ∀ τ ∈ W, eval (θ τ) Q = 0)
def Hom (q : Ideal (MvPolynomial (Fin n) ℂ)) : Prop := ∀ G ∈ q, ∀ k, homogeneousComponent k G ∈ q

theorem coneImpl (fx : subgroupRingAut) (hM : F.ModelInProof Y θ 𝒯) (e : κ ≃ Fin n) {W : Set A} (hW : F.Subvariety Y (F.isHomogeneousIdentity θ) W) :
    ∃ q : Ideal (MvPolynomial (Fin n) ℂ), q.IsPrime ∧ Hom q ∧ SrcCompatAevalIffTgtData θ e q W := by
  obtain ⟨τ, hτ⟩ := hW.2.1
  obtain ⟨c₀, h0⟩ := Function.ne_iff.1 (hM.ne τ (by obtain ⟨T, -, rfl⟩ := hW.1; exact hτ.1))
  obtain ⟨p0, p1, -⟩ := ((fx.coeffX_3 A κ Y θ 𝒯 hM).2 c₀).1 W hW ⟨τ, hτ, h0⟩
  obtain ⟨B, _, _, z, hz⟩ := ModularOptimalSubvarieties.R.aevalIff_23 (F.existsDifferentiableOnMetric θ c₀ W)
  have h : ∀ (Q : MvPolynomial (Fin n) ℂ) k, Q.IsHomogeneous k → (aeval (fun i => Polynomial.X *
      Polynomial.C ((z ∘ e.symm) i)) Q = 0 ↔ aeval (z ∘ e.symm) Q = 0) := fun Q k hQ => by
    rw [SiegelOptimalBounds.X.aevalEqPolynomial_4 hQ, mul_eq_zero_iff_left (pow_ne_zero _ Polynomial.X_ne_zero), Polynomial.C_eq_zero]
  refine ⟨RingHom.ker (aeval fun i => Polynomial.X * Polynomial.C ((z ∘ e.symm) i)), RingHom.ker_isPrime _,
    fun G g k => (h _ k (homogeneousComponent_isHomogeneous k G)).2 (SiegelOptimalBounds.X.aevalEqZero_15 g k), fun Q k hQ =>
      (h _ k hQ.rename_isHomogeneous).trans ?_⟩
  rw [aeval_rename, Function.comp_assoc, e.symm_comp_self, Function.comp_id, hz]
  exact ⟨fun u τ' v => (p1.ge v).2 Q u k hQ, evalEqZero_31 hQ c₀⟩

def subringMvPowerSeries (θ : A → κ → ℂ) (w : ℕ) (ω : ℝ) (W : Set A) : Prop :=
  ∀ c : Fin (w + 2) → κ, ∃ (e : ℕ) (P : MvPolynomial (Fin (w + 2)) ℂ), (e : ℝ) ≤ ω ∧ P ≠ 0 ∧ SubfieldWittVectorCondition Set.univ e P ∧
    ∀ τ ∈ W, eval (θ τ ∘ c) P = 0
def MvPolynomialTotalDegreeCondition_2 (Y : Set A) (θ : A → κ → ℂ) (𝒯 : Finset (Finset κ)) (b : ℕ) : Prop :=
  ∀ c₀, ∃ 𝓔 : Set (MvPolynomial κ ℂ), (∀ f ∈ 𝓔, f.totalDegree ≤ b ∧ f ∈ F.existsDifferentiableOnMetric θ c₀ Y) ∧ ∀ T ∈ 𝒯,
    ∀ x : κ → ℂ, (∀ f ∈ 𝓔, aeval x f = 0) → ∏ i ∈ T, x i ≠ 0 → ∃ τ ∈ Y, θ τ c₀ ≠ 0 ∧ F.totalDegreeEqAeval θ c₀ τ = x

theorem existsIdealMvPolynomial (fx : subgroupRingAut) (hM : F.ModelInProof Y θ 𝒯) {b d : ℕ} (hE : MvPolynomialTotalDegreeCondition_2 Y θ 𝒯 b) (hb : b + 1 ≤ d) (e : κ ≃ Fin n) {K : Set ℂ}
    {p q₀ : Ideal (MvPolynomial (Fin n) ℂ)} (hp : p.IsPrime) (hd : ModularOptimalSubvarieties.MvPolynomialEvalCondition_10 K d p) {W₀ : Set A} {τ : A} (t1 : τ ∈ W₀)
    (t2 : τ ∈ Y) (l : p ≤ q₀) (h0 : SrcCompatAevalIffTgtData θ e q₀ W₀) :
    (∃ G ∉ p, G.totalDegree ≤ d ∧ ∀ q, ∀ W ⊆ Y, Hom q → SrcCompatAevalIffTgtData θ e q W → p ≤ q → G ∈ q) ∨
      ∃ V, F.Subvariety Y (F.isHomogeneousIdentity θ) V ∧ SrcCompatAevalIffTgtData θ e p V ∧ subringMvPowerSeries θ (F.dim Y (F.isHomogeneousIdentity θ) V) d V := by
  classical
  refine or_iff_not_imp_left.2 fun no => ?_
  obtain ⟨B, _, _, x, hx⟩ := ModularOptimalSubvarieties.R.aevalIff_23 p
  have hy : ∀ Q : MvPolynomial κ ℂ, aeval (x ∘ e) Q = 0 ↔ rename e Q ∈ p := fun Q => by rw [← aeval_rename, hx]
  obtain ⟨c₀, c1⟩ := Function.ne_iff.1 (hM.ne τ t2)
  obtain ⟨T, T1, T2Impl⟩ := hM.aevalIdentity_3 τ t2
  obtain ⟨𝓔, e1, e2⟩ := hE c₀
  obtain ⟨V, v1, v2, v3⟩ := chartImpl fx hM (y := x ∘ e) (c₀ := c₀) (fun u => c1 ((eval_X c₀).symm.trans
      ((h0 _ 1 (isHomogeneous_X ℂ c₀)).1 (l ((hy _).1 ((aeval_X _ _).trans u))) τ t1))) T1
    (fun u => T2Impl (by simpa using (h0 _ _ (prodMemMvPolynomial_2 T)).1 (l ((hy _).1 u)) τ t1)) (e2 T T1) fun f hf => (hy _).2
      (by_contra fun u => no ⟨_, u, (totalDegree_rename_le _ _).trans ((isHomogeneousTotalDegree c₀ f).totalDegree_le.trans
        ((Nat.succ_le_succ (e1 f hf).1).trans hb)), fun q W a _ h _ => (h _ _ (isHomogeneousTotalDegree c₀ f)).2
          fun τ' v => evalEqZero_98 (e1 f hf).2 τ' (a v)⟩)
  have gLePow := (dimBound hp hx).trans ((ModularOptimalSubvarieties.R.rangeSubsetIffTransEqLe (g := x ∘ e) fun i =>
    sSubsetIntermediateField _ ⟨e.symm i, congrArg x (e.apply_symm_apply i)⟩).trans v2)
  refine ⟨V, v1, fun Q k hQ => (hy Q).symm.trans (v3 Q k hQ), fun c => ?_⟩
  by_cases inj : Function.Injective c
  · have i2Impl := e.injective.comp inj
    obtain ⟨S, s1, s2⟩ := exists_subset_card_eq (s := univ.image (e ∘ c)) (n := UnlikelyIntersections.trdegMvPolynomial p + 1) (by
      rw [card_image_of_injective _ i2Impl, card_fin]; omega)
    obtain ⟨G, g1, g2, continuousLinearMapInProof, subgroupInProof_2, -⟩ := hd S s2
    obtain ⟨P, rfl⟩ := exists_rename_eq_of_vars_subset_range G _ i2Impl fun i hi => by simpa using s1 (subgroupInProof_2 hi)
    obtain ⟨k, k1Impl, k2Impl⟩ := SiegelOptimalBounds.X.detLogLeToSubring (AddMonoidHom.id _) g2
    have k3 := homogeneousComponent_isHomogeneous k P
    have k4 := homogeneousComponent_isHomogeneous k (rename (e ∘ c) P)
    have k5 : homogeneousComponent k (rename (e ∘ c) P) ∈ p := by_contra fun u =>
      no ⟨_, u, k4.totalDegree_le.trans (k1Impl.trans continuousLinearMapInProof), fun q W _ a _ h => a _ (h g1) k⟩
    replace k2Impl : homogeneousComponent k (rename (e ∘ c) P) ≠ 0 := k2Impl
    replace k1Impl : k ≤ (rename (e ∘ c) P).totalDegree := k1Impl
    rw [← rename_homogeneousComponent] at k2Impl
    rw [← rename_homogeneousComponent, ← rename_rename] at k5
    refine ⟨d, _, le_rfl, fun u => k2Impl (by rw [u, map_zero]), ⟨⟨k, k1Impl.trans continuousLinearMapInProof, k3⟩, fun _ => trivial⟩, fun τ' v => ?_⟩
    rw [← eval_rename]
    exact (v3 _ k k3.rename_isHomogeneous).1 ((hy _).2 k5) τ' v
  · obtain ⟨i, j, u, ne⟩ := Function.not_injective_iff.1 inj
    exact ⟨d, X i - X j, le_rfl, sub_ne_zero.2 (X_injective.ne ne), ⟨⟨1, by omega,
      (isHomogeneous_X ℂ i).sub (isHomogeneous_X ℂ j)⟩, fun _ => trivial⟩, fun τ' _ => by simp [u]⟩

omit [Fintype κ] in
theorem xLeY {e : κ ≃ Fin n} {p q : Ideal (MvPolynomial (Fin n) ℂ)} {W : Set A} (h : Hom q) (h1 : SrcCompatAevalIffTgtData θ e q W)
    (h2 : SrcCompatAevalIffTgtData θ e p W) : q ≤ p := fun G g => by
  rw [← sum_homogeneousComponent G]
  refine sum_mem fun k _ => ?_
  have a := (homogeneousComponent_isHomogeneous k G).rename_isHomogeneous (f := e.symm)
  have b := (h2 _ k a).trans (h1 _ k a).symm
  rw [rename_rename, e.self_comp_symm, rename_id_apply] at b
  exact b.2 (h G g k)

theorem aevalNeEval {g M b : ℕ} (hq : ∀ T, T ∈ univFilter_2 g M ↔ GaloisOrbitLemmas.CardSubalgebraCondition T) (h : MvPolynomialSubmoduleCondition_4 g M b) : MvPolynomialTotalDegreeCondition_2 (pNeEval g) (spanBound M) (univFilter_2 g M) b := by
  intro c₀
  obtain ⟨𝓔, h1, h2, h3⟩ := h c₀
  generalize ex (1 / (8 * M ^ 2)) = ζ at h2 h3
  have dg : ∀ f ∈ 𝓔, f.totalDegree ≤ b := fun f hf =>
    (Finset.sup_mono (support_map_of_injective f (RingHom.injective_int (algebraMap ℤ ℂ))).ge).trans
      (valuationSubringOver.totalDegreeLeD_2 (P := map (algebraMap ℤ ℂ) f) fun t ρ u v => by rw [eval_map, ← aeval_def]; exact h1 f hf t ρ u v)
  have ev : ∀ (x : toLexInProof g M → ℂ) (f : MvPolynomial (Option (toLexInProof g M)) ℤ), aeval x (aeval (fun o : Option (toLexInProof g M) =>
      (o.elim (C ζ) X : MvPolynomial (toLexInProof g M) ℂ)) f) = aeval (fun o : Option (toLexInProof g M) => o.elim ζ x) f := fun x f =>
    (comp_aeval_apply _ (aeval x : MvPolynomial (toLexInProof g M) ℂ →ₐ[ℂ] ℂ).toRingHom.toIntAlgHom f).trans
      (congrArg (aeval · f) (_root_.funext fun o => by cases o <;> simp))
  refine ⟨aeval (fun o : Option (toLexInProof g M) => (o.elim (C ζ) X : MvPolynomial (toLexInProof g M) ℂ)) '' 𝓔,
    Set.forall_mem_image.2 fun f hf => ⟨le_trans ?_ (dg f hf), ?_⟩, fun T hT x a b =>
      h3 x (fun f hf => (ev x f).symm.trans (a _ ⟨f, hf, rfl⟩)) ⟨T, (hq T).1 hT, prod_ne_zero_iff.1 b⟩⟩
  · conv_lhs => rw [f.as_sum, map_sum]
    refine totalDegree_finsetSum_le fun m hm => le_trans ?_ (le_totalDegree hm)
    rw [aeval_monomial, ← Algebra.smul_def]
    refine (totalDegree_smul_le _ _).trans ((totalDegree_finsetProd _ _).trans (sum_le_sum fun i _ =>
      (totalDegree_pow _ _).trans ?_))
    cases i <;> simp
  · rintro _ ⟨τ, hτ, rfl⟩
    exact (ev _ f).trans (h2 τ hτ.1 hτ.2 f hf)

theorem ackBound {b x : ℕ} {f : ℕ → ℕ} (hb : ContainsSpecialLinearImpl b) (hn : n ≤ b) (f1 : Monotone f) (f2 : ∀ x, x ≤ f x) (hx : b ≤ x) :
    ((fun e => f e ^ 2 ^ (n + 5))^[n + 1] x) ^ (n + 1) ^ 2 ≤ (fun e => E 1 (f e))^[b + 2] x := by
  have m := Function.monotone_iterate_of_id_le (f := fun e => E 1 (f e)) fun e => (f2 e).trans (rBound 1 _)
  have h0 : ∀ k, b ≤ f ((fun e => E 1 (f e))^[k] x) := fun k => hx.trans ((m (Nat.zero_le k) x).trans (f2 _))
  have h : ∀ k, (fun e => f e ^ 2 ^ (n + 5))^[k] x ≤ (fun e => E 1 (f e))^[k] x := fun k => by
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact integralBoundEqMin (hb.mono (h0 k)) (Le.mono (j := 5) (Le.pow (Le.subInProof_2 (f1 ih)) (Le.pow (j := 1) Le.ackBound
        (Le.add (Le.subInProof_2 (hn.trans (h0 k))) Le.ackBound))))
  rw [Function.iterate_succ_apply' _ (b + 1)]
  exact integralBoundEqMin (hb.mono (h0 _)) (Le.mono (j := 5) (Le.pow (Le.subInProof_2 ((h _).trans ((m (Nat.succ_le_succ hn) x).trans (f2 _))))
    (Le.pow (j := 1) (Le.add (Le.subInProof_2 (hn.trans (h0 _))) Le.ackBound) Le.ackBound)))

theorem traceIdentity_3 (hq : ∀ g M, 0 < M → ∀ T, T ∈ univFilter_2 g M ↔ GaloisOrbitLemmas.CardSubalgebraCondition T) (fx : subgroupRingAut) : SubringContainsSpecialLinear_4 := by
  rintro g M b f lv eq hb hm f1 f2 mulIdentity_5 δ V ⟨𝒢, g1, hV⟩
  have hM := fx.coeffX_7 g M _ lv.1
  have hE := aevalNeEval (hq g M lv.1.1) eq
  obtain ⟨n, hn, ⟨e⟩⟩ : ∃ n ≤ b, Nonempty (toLexInProof g M ≃ Fin n) :=
    ⟨_, le_trans (by simp [two_mul]) hm, ⟨Fintype.equivFin _⟩⟩
  have u := ackBound hb hn f1 f2 (show b ≤ δ + b + 1 by omega)
  have b0Impl : 65536 ≤ b := hb
  have sY : ∀ W, NcardUnivCondition M V W → W ⊆ pNeEval g := fun W h τ t => (hV.le (h.2.1 t)).1
  choose! q q1Impl q2Impl q3Impl using fun W (h : NcardUnivCondition M V W) => coneImpl fx hM e h.1
  have one : ∀ {d p} G, G ∉ p → G.totalDegree ≤ f d → 1 ≤ d → (∀ W, NcardUnivCondition M V W → p < q W → G ∈ q W) →
      ∃ Fs : Finset (MvPolynomial (Fin n) ℂ), Fs.card ≤ f d ∧ (∀ F ∈ Fs, ModularOptimalSubvarieties.subringInProof_3 ((⊤ : IntermediateField ℚ ℂ) : Set ℂ) (f d)
        univ F ∧ F ∉ p) ∧ ∀ r ∈ q '' {W | NcardUnivCondition M V W}, p < r → ∃ F ∈ Fs, F ∈ r := fun {d p} G a1 a2 a3 a4Impl =>
    ⟨{G}, (card_singleton G).trans_le (a3.trans (f2 d)), fun F hF => by
      rw [mem_singleton.1 hF]
      exact ⟨⟨fun h => a1 (h ▸ p.zero_mem), a2, subset_univ _, fun _ => IntermediateField.mem_top⟩, a1⟩,
      Set.forall_mem_image.2 fun W h l => ⟨G, mem_singleton_self G, a4Impl W h l⟩⟩
  obtain ⟨t1, t2, t3Impl⟩ := ModularOptimalSubvarieties.replaceLeSelfPowMap (ModularOptimalSubvarieties.relLiftMap ModularOptimalSubvarieties.genSubmodule ModularOptimalSubvarieties.liftInProof_9) n (δ + b + 1) ⊤ f
    (q '' {W | NcardUnivCondition M V W}) (by omega) (by omega) f1 f2 (Set.forall_mem_image.2 q1Impl) fun d p hd hp hR => by
      by_cases ex : ∃ W, NcardUnivCondition M V W ∧ p < q W
      swap
      · exact ⟨∅, Nat.zero_le _, fun _ h => absurd h (notMem_empty _),
          Set.forall_mem_image.2 fun W h l => absurd ⟨W, h, l⟩ ex⟩
      obtain ⟨W₀, w1Impl, w2Impl⟩ := ex
      obtain ⟨τ, hτ⟩ := w1Impl.1.2.1
      obtain ⟨G, a1, a2, a3⟩ | ⟨V', v1, v2, v3⟩ := existsIdealMvPolynomial fx hM hE (show b + 1 ≤ d by omega) e hp hR hτ (sY _ w1Impl hτ) w2Impl.le
        (q3Impl _ w1Impl)
      · exact one G a1 (a2.trans (f2 d)) (by omega) fun W h l => a3 _ W (sY W h) (q2Impl W h) (q3Impl W h) l.le
      by_cases c : ∀ P ∈ 𝒢, rename e P ∈ p
      · obtain ⟨Θ, ⟨⟨k, k1Impl, k2Impl⟩, -⟩, ⟨σ, s1, s2⟩, s3Impl⟩ := mulIdentity_5 d V' v1 v3
        refine one (rename e Θ) (fun h => s2 ((v2 Θ k k2Impl).1 h σ s1)) ((totalDegree_rename_le _ _).trans
          (k2Impl.totalDegree_le.trans k1Impl)) (by omega) fun W h l => (q3Impl W h Θ k k2Impl).2 ?_
        have c1 : W ⊆ V' := gNeSpan v1.1 h.1.1 fun Q k a b => (q3Impl W h Q k a).1 (l.le ((v2 Q k a).2 b))
        refine s3Impl W h.1 c1 (h.2.2 V' v1 (c1.ssubset_of_ne fun z => l.not_ge (xLeY (q2Impl W h) (q3Impl W h) (z ▸ v2)))
          fun σ s => hV.ge ⟨by obtain ⟨T, -, rfl⟩ := v1.1; exact s.1, fun P a => ?_⟩)
        obtain ⟨⟨k, -, k2Impl⟩, -⟩ := g1 P a
        exact (v2 P k k2Impl).1 (c P a) σ s
      · obtain ⟨P, c⟩ := not_forall.1 c
        obtain ⟨a, c⟩ := Classical.not_imp.1 c
        obtain ⟨⟨k, k1Impl, k2Impl⟩, -⟩ := g1 P a
        exact one _ c ((totalDegree_rename_le _ _).trans (k2Impl.totalDegree_le.trans (le_trans (by omega) (f2 d))))
          (by omega) fun W h _ => (q3Impl W h P k k2Impl).2 fun σ s => (hV.le (h.2.1 s)).2 P a
  have eq : ∀ {W W' r}, Sub M W → Sub M W' → SrcCompatAevalIffTgtData (spanBound M) e r W → SrcCompatAevalIffTgtData (spanBound M) e r W' → W = W' := fun a b c d =>
    (gNeSpan b.1 a.1 fun Q k h z => (c Q k h).1 ((d Q k h).2 z)).antisymm
      (gNeSpan a.1 b.1 fun Q k h z => (d Q k h).1 ((c Q k h).2 z))
  have inj : Set.InjOn q {W | NcardUnivCondition M V W} := fun W h W' h' z => eq h.1 h'.1 (q3Impl W h) (z ▸ q3Impl W' h')
  have primrecGtUnpair : δ + b + 1 ≤ (fun e => E 1 (f e))^[b + 2] (δ + b + 1) :=
    Function.monotone_iterate_of_id_le (f := fun e => E 1 (f e))
    (fun e => (f2 e).trans (rBound 1 _)) (Nat.zero_le (b + 2)) (δ + b + 1)
  generalize (fun e => E 1 (f e))^[b + 2] (δ + b + 1) = ω at u primrecGtUnpair ⊢
  refine ⟨t1.of_finite_image inj, (inj.ncard_image.ge.trans t2).trans u, fun W h => ?_⟩
  obtain ⟨τ, hτ⟩ := h.1.2.1
  obtain ⟨G, a1, -, a3⟩ | ⟨V', v1, v2, v3⟩ := existsIdealMvPolynomial fx hM hE (show b + 1 ≤ ω by omega) e (q1Impl W h) (ModularOptimalSubvarieties.R.unfoldInProof_5
    ((Nat.le_self_pow (by positivity) _).trans u) (t3Impl _ ⟨W, h, rfl⟩)) hτ (sY W h hτ) le_rfl (q3Impl W h)
  · exact absurd (a3 _ W (sY W h) (q2Impl W h) (q3Impl W h) le_rfl) a1
  · obtain rfl := eq h.1 v1 (q3Impl W h) v2
    exact v3

end SiegelOptimalBounds.U.SubringContainsSpecialLinear_4
