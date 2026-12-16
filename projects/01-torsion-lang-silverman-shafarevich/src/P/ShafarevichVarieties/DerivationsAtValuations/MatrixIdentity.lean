import P.ShafarevichVarieties.ComputableSearch.BoundedDegree
set_option autoImplicit false

noncomputable section
open MvPolynomial Topology SmoothHypersurfaces MeasureTheory Matrix
open Filter hiding map
open scoped InnerProductSpace
namespace ProjectiveVarieties.MultilinearMapInnerProductSpaceTheory
variable {k A J J' : Type} [Field k] [CommRing A] {σ : DepTauCardDepData} {p q N : ℕ}

theorem subringIffEval (G : J → AddSubmonoidSubmoduleCarrier N A) (φ : A →+* ℂ) (x : Fin N → ℂ) : subringInProof_3 (gen G) φ x ↔ x ∈ coneImpl (toAffinePoint φ G) :=
  and_congr_right fun _ => ⟨fun h j => (eval_map φ x (G j)).trans (h _ (Ideal.subset_span ⟨j, rfl⟩)), fun h _ m =>
    (Ideal.span_le (I := RingHom.ker (eval₂Hom φ x))).2 (by
      rintro _ ⟨j, rfl⟩
      exact (eval_map φ x (G j)).symm.trans (h j)) m⟩

theorem valueEqZero_407 {G : J → AddSubmonoidSubmoduleCarrier N A} {φ : A →+* ℂ} {x : Fin N → ℂ} (h : subringInProof_3 (gen G) φ x) (w : Fin N → ℂ) :
    w ∈ tangent (gen G) φ x ↔ ∀ j, ∑ i, eval₂ φ x (pderiv i (G j)) * w i = 0 := by
  refine ⟨fun e j => e _ (Ideal.subset_span ⟨j, rfl⟩), fun e f m => ?_⟩
  induction m using Submodule.span_induction with
  | mem _ m =>
    obtain ⟨j, rfl⟩ := m
    exact e j
  | zero => simp
  | add f g _ _ a b => simp only [map_add, eval₂_add, add_mul, Finset.sum_add_distrib, a, b, add_zero]
  | smul c f m a =>
    simp only [smul_eq_mul, pderiv_mul, eval₂_add, eval₂_mul, h.2 f m, mul_zero, zero_add, mul_assoc, ← Finset.mul_sum, a]

theorem tangentIff {G : J → AddSubmonoidSubmoduleCarrier N A} {φ : A →+* ℂ} {x : Fin N → ℂ} (h : subringInProof_3 (gen G) φ x) (w : Fin N → ℂ) :
    w ∈ tangent (gen (toAffinePoint φ G)) (RingHom.id ℂ) x ↔ w ∈ tangent (gen G) φ x := by
  have h1 := (subringIffEval G φ x).1 h
  rw [valueEqZero_407 h, valueEqZero_407 ((subringIffEval (toAffinePoint φ G) (RingHom.id ℂ) x).2 ⟨h1.1, fun j => by rw [toAffinePoint, MvPolynomial.map_id]; exact h1.2 j⟩)]
  simp only [toAffinePoint, pderiv_map, eval₂_map, RingHom.id_comp]

theorem ringHomIdentity_2 (P : GenData σ A) (φ : A →+* ℂ) (β : Fin σ.q) (x : Fin σ.N' → ℂ) (i : Fin σ.r) :
    (P.toAffinePoint φ).mvPolynomialEqAeval (RingHom.id ℂ) β x i = P.mvPolynomialEqAeval φ β x i := by
  ext j
  simp only [GenData.mvPolynomialEqAeval, GenData.toAffinePoint, eval₂_map, RingHom.id_comp]

theorem ringHomIdentity (P : GenData σ A) (φ : A →+* ℂ) (β : Fin σ.q) (x : Fin σ.N' → ℂ) (w) :
    (P.toAffinePoint φ).natDegreeIdentity (RingHom.id ℂ) β x w = P.natDegreeIdentity φ β x w := by
  simp only [GenData.natDegreeIdentity, GenData.toAffinePoint, pderiv_map, eval₂_sub, eval₂_mul, eval₂_map, RingHom.id_comp]

variable [Algebra k ℂ] [Algebra k A] [Fintype J] [Fintype J'] {u u' : ℕ} {θ : AddSubmonoidIsFormCondition σ.N' J'} {ϑ : AddSubmonoidMultilinearMapCarrier σ J'}
  {ν : (J' → addSubmonoidInProof σ.N') → GenData σ ℂ → ℝ} {G : J → AddSubmonoidSubmoduleCarrier σ.N A} {G' : J' → AddSubmonoidSubmoduleCarrier σ.N' A} {P : GenData σ A}

def matrixIdentity_5 (ϑ : AddSubmonoidMultilinearMapCarrier σ J') (δ : Fin p → Derivation k A A) (G' : J' → AddSubmonoidSubmoduleCarrier σ.N' A) (P : GenData σ A) (φ : A →ₐ[k] ℂ) (j : ℕ) :
    MultilinearMap ℂ (fun _ : Fin j => Fin p → ℂ) ProjectiveVarietiesCarrier := (ϑ (toAffinePoint (φ : A →+* ℂ) G') (P.toAffinePoint (φ : A →+* ℂ)) j).compLinearMap
  fun _ => Fintype.linearCombination ℂ fun a => toAffinePoint (φ : A →+* ℂ) fun j => coeffIdentity_6 (δ a) (G' j)

omit [Fintype J'] in
theorem matrixIdentityIdentity_13 (δ : Fin p → Derivation k A A) (φ : A →ₐ[k] ℂ) {j : ℕ} (v : Fin j → Fin p → ℂ) :
    matrixIdentity_5 ϑ δ G' P φ j v = powGt_2 ϑ δ G' P φ v := rfl

theorem fderivIdentity_2 (co : ArithmeticAbelianHeightsCondition_5) (S : AddSubmonoidIterBaseInclusionData k u u' θ ϑ ν G G' P) {U : Set (Fin q → ℂ)} {Φ : (Fin q → ℂ) → A →ₐ[k] ℂ}
    (o : IsOpen U) (analyticAtGtPolynomial : ∀ x, AnalyticOnNhd ℂ (fun w => Φ w x) U) :
    ChartMvPolynomialChartAtSourceData U (fun w => toAffinePoint (Φ w : A →+* ℂ) G) (fun w => toAffinePoint (Φ w : A →+* ℂ) G') (fun w => P.toAffinePoint (Φ w : A →+* ℂ)) ∧
      ∀ (δ : Fin p → Derivation k A A) w (j : ℕ) (v : Fin j → Fin q → ℂ) (c : Fin j → Fin p → ℂ),
        (∀ i x, fderiv ℂ (fun w' => Φ w' x) w (v i) = ∑ a, c i a * Φ w (δ a x)) →
        valuationBound_10 ϑ (fun w => toAffinePoint (Φ w : A →+* ℂ) G') (fun w => P.toAffinePoint (Φ w : A →+* ℂ)) w v = powGt_2 ϑ δ G' P (Φ w) c :=
  ⟨(co q k A J J' U Φ o analyticAtGtPolynomial).2 σ G G' P S.base S.top S.patch, fun δ w j v c h => congrArg
    (fun t => ϑ (toAffinePoint (Φ w : A →+* ℂ) G') (P.toAffinePoint (Φ w : A →+* ℂ)) j t) (_root_.funext fun i =>
    ((co q k A J' J' U Φ o analyticAtGtPolynomial).1 _ _ _ 0 0 G' S.top).2.2 p δ (c i) w (v i) (h i))⟩

theorem evalIffFilter (co : ArithmeticAbelianHeightsCondition_5) (S : AddSubmonoidIterBaseInclusionData k u u' θ ϑ ν G G' P) (δ : Fin p → Derivation k A A) (φ : A →ₐ[k] ℂ) :
    powGt_2 ϑ δ G' P φ ![] ≠ 0 := fun z => by
  obtain ⟨c, e⟩ := fderivIdentity_2 (p := p) (q := 0) co S (Φ := fun _ => φ) isOpen_univ fun _ => analyticOnNhd_const
  obtain ⟨x, β, w, h1, h2, h3⟩ := S.ne φ
  exact h3 ((ringHomIdentity P _ β x w).symm.trans (S.iter.ne 0 _ _ _ _ c 0 trivial ((e δ 0 0 ![] ![] fun i => i.elim0).trans z) x
    ((subringIffEval G' _ x).1 h1) β w fun a => (tangentIff h1 _).2 (h2 a)))

end ProjectiveVarieties.MultilinearMapInnerProductSpaceTheory
