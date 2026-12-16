module
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.NNeAddSubgroup

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.ArithmeticCondition_23
open MvPolynomial

variable (S : UltrafilterTendstoTendstoCharZero) {K K₀ : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
  [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]

private theorem aevalEqAlgebraMap_2 {R T σ : Type} [CommSemiring R] [CommSemiring T] [Algebra R T]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : T) (x : σ → T) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdegImpl : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdegImpl]
  ring

private theorem aevalIff_14 {k : Type} [Field k] {r : ℕ} {ι : Type}
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : LogForms ρ} {E L : Type} [Field E] [Field L] [Algebra k L] [Algebra E L]
    {P : ω.Point L} {x}
    (h : P.SrcCompatAevalIffTgtData x) {q : MvPolynomial (Fin (r + 1)) E} {e : ℕ} (hq : q.IsHomogeneous e) :
    aeval P.1.rep q = 0 ↔ aeval x q = 0 := by
  obtain ⟨u, hu, hx⟩ := LogForms.Point.SrcCompatAevalIffTgtData.existsAlgebraMapRange h (LogForms.Point.repInProof P)
  rw [hx, aevalEqAlgebraMap_2 hq, mul_eq_zero, or_iff_right (pow_ne_zero _ hu)]

private theorem aevalIdentity_21 {σ R A B : Type} [CommSemiring R] [CommSemiring A] [CommSemiring B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) (x : σ → A) (p : MvPolynomial σ R) :
    aeval (fun l => f (x l)) p = f (aeval x p) := by
  rw [← AlgHom.comp_apply, comp_aeval]

private theorem evalEqAeval_35 (x : Fin (S.r + 1) → S.E) (F : MvPolynomial (Fin (S.r + 1)) S.E) :
    eval x F = aeval x F := rfl

private theorem aevalIdentity_907 {A : Type} [CommRing A] [Algebra S.k A] [Algebra S.E A] [IsScalarTower S.k S.E A]
    (z : Fin (S.r + 1) → A) (a : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E)
    (F : MvPolynomial (Fin (S.r + 1)) S.k) :
    aeval (fun l => aeval z (a l)) F = aeval z (bind₁ a (map (algebraMap S.k S.E) F)) := by
  rw [aeval_bind₁, aeval_map_algebraMap]

theorem hIdentity_9 {P : S.G.Point K} {H : AddSubgroup (S.G.Point S.E)} (h : S.supportMatrix P = H) :
    S.addSubgroupPoint P = H := by
  ext b
  rw [S.supportMatrixIff P b]
  constructor
  · intro hb
    have h0 : (0 : S.G.Point S.E) ∈ S.supportMatrix P := by rw [h]; exact H.zero_mem
    have h1 := hb 0 h0
    rw [h, zero_add] at h1
    exact h1
  · intro hb p hp
    rw [h] at hp ⊢
    exact H.add_mem hp hb

theorem evalEqZero_9 {Z : S.G.Point K₀} {p : S.G.Point S.E} {ζ : Fin (S.r + 1) → K₀} {x : Fin (S.r + 1) → S.E}
    {o : Fin (S.r + 1)} (hZImpl : Z.SrcCompatAevalIffTgtData ζ) (hp : p.SrcCompatAevalIffTgtData x) (hζ : ζ o = 1) (hx : x o = 1) (h : Z.Specialises S.E p)
    {F : MvPolynomial (Fin (S.r + 1)) S.E} (hF : aeval ζ F = 0) : eval x F = 0 := by
  rw [evalEqAeval_35]
  exact (LogForms.Point.aevalEqZero_5 (E := S.E) hZImpl hp hζ hx).1 h F hF

theorem existsAddSubgroupPoint {Z : S.G.Point K₀} {ζ : Fin (S.r + 1) → K₀} {o : Fin (S.r + 1)} (hZImpl : Z.SrcCompatAevalIffTgtData ζ)
    (hζ : ζ o = 1) {p : S.G.Point S.E} {x : Fin (S.r + 1) → S.E} (hp : p.SrcCompatAevalIffTgtData x) (hx : x o = 1)
    (hZp : Z.Specialises S.E p) : ∃ J : AddSubgroup (S.G.Point K₀ × S.G.Point S.E),
      (∀ (Q : S.G.Point K₀) (a : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E),
        Q.SrcCompatAevalIffTgtData (fun l => aeval ζ (a l)) → ∀ b, S.ω.Λ b = ∅ → eval x (a b) ≠ 0 →
          ∃ q : S.G.Point S.E, q.SrcCompatAevalIffTgtData (fun l => eval x (a l)) ∧ (Q, q) ∈ J) ∧
      (∀ Q q, (Q, q) ∈ J → ∃ a : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E,
        Q.SrcCompatAevalIffTgtData (fun l => aeval ζ (a l)) ∧ q.SrcCompatAevalIffTgtData fun l => eval x (a l)) ∧
      ∀ Q q, (Q, q) ∈ J → Q.Specialises S.E q := by
  classical
  set ψ := (aeval ζ : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] K₀).rangeRestrict
  have hψ : Function.Surjective ψ := AlgHom.rangeRestrict_surjective _
  have incInProof_2 : ∀ F, ((ψ F : K₀)) = aeval ζ F := fun F => rfl
  have hkerImpl : ∀ F ∈ RingHom.ker ψ, (aeval x : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] S.E) F = 0 := by
    intro F hF
    rw [RingHom.mem_ker] at hF
    have h0 : aeval ζ F = 0 := by rw [← incInProof_2, hF]; rfl
    rw [← evalEqAeval_35]
    exact evalEqZero_9 S hZImpl hp hζ hx hZp h0
  let φ := (Ideal.Quotient.liftₐ (RingHom.ker ψ) (aeval x) hkerImpl).comp
    (Ideal.quotientKerAlgEquivOfSurjective hψ).symm.toAlgHom
  have hφ : ∀ F, φ (ψ F) = eval x F := by
    intro F
    have he : (Ideal.quotientKerAlgEquivOfSurjective hψ).symm (ψ F) = Ideal.Quotient.mk _ F := by
      rw [AlgEquiv.symm_apply_eq]; rfl
    change Ideal.Quotient.liftₐ (RingHom.ker ψ) (aeval x) hkerImpl
      ((Ideal.quotientKerAlgEquivOfSurjective hψ).symm (ψ F)) = eval x F
    rw [he, Ideal.Quotient.liftₐ_apply]
    rfl
  obtain ⟨J, hJImpl, -⟩ := S.realEqCell (K := K₀) (L := S.E) (Subalgebra.val _) Subtype.val_injective φ
  have hb : ∀ Q q, (Q, q) ∈ J → ∃ a : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E,
      Q.SrcCompatAevalIffTgtData (fun l => aeval ζ (a l)) ∧ q.SrcCompatAevalIffTgtData fun l => eval x (a l) := by
    intro Q q hQq
    obtain ⟨z, hQz, hqz⟩ := (hJImpl Q q).1 hQq
    choose a ha using fun l => hψ (z l)
    refine ⟨a, ?_, ?_⟩
    · convert hQz using 2 with l
      rw [← ha l]; rfl
    · convert hqz using 2 with l
      rw [← ha l, hφ]
  refine ⟨J, ?_, hb, ?_⟩
  · intro Q a hQ b hb0Impl hNeInProof
    have heq : ∀ i, aeval (fun l => eval x (a l)) (S.ρ i) = 0 := by
      intro i
      have h0 := LogForms.Point.SrcCompatAevalIffTgtData.aevalIffEval S.homogeneous hQ i
      rw [aevalIdentity_907] at h0
      have h1 := evalEqZero_9 S hZImpl hp hζ hx hZp h0
      rw [evalEqAeval_35, ← aevalIdentity_907] at h1
      exact h1
    obtain ⟨q, hq⟩ : ∃ q : S.G.Point S.E, q.SrcCompatAevalIffTgtData fun l => eval x (a l) :=
      LogForms.Point.existsPoint S.homogeneous heq ⟨b, hb0Impl, hNeInProof⟩
    refine ⟨q, hq, (hJImpl Q q).2 ⟨fun l => ψ (a l), ?_, ?_⟩⟩
    · exact hQ
    · convert hq using 2 with l
      exact hφ (a l)
  · intro Q q hQq
    unfold LogForms.Point.Specialises
    intro F e hF h0
    obtain ⟨a, hQ, hq⟩ := hb Q q hQq
    rw [aevalIff_14 hQ hF] at h0
    rw [aevalIff_14 hq hF]
    have h1 : aeval ζ (bind₁ a F) = 0 := by rw [aeval_bind₁]; exact h0
    have h2 := evalEqZero_9 S hZImpl hp hζ hx hZp h1
    rw [evalEqAeval_35, aeval_bind₁] at h2
    exact h2

theorem valueEqZero_211 {q : S.G.Point S.E} (h : (0 : S.G.Point K₀).Specialises S.E q) : q = 0 := by
  classical
  set e0 := (0 : S.G.Point S.E).1.rep
  have h0 : (0 : S.G.Point K₀).SrcCompatAevalIffTgtData fun l => algebraMap S.E K₀ (e0 l) := by
    have h1 := S.G.pointGtHIdentityGt S.homogeneous (IsScalarTower.toAlgHom S.k S.E K₀)
      (LogForms.Point.repInProof (0 : S.G.Point S.E))
    rw [map_zero] at h1
    exact h1
  obtain ⟨m, hm⟩ : ∃ m, e0 m ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact (0 : S.G.Point S.E).1.rep_nonzero (funext hcon)
  have hrel : ∀ l, e0 m * q.1.rep l = e0 l * q.1.rep m := by
    intro l
    have hF : (C (e0 m) * X l - C (e0 l) * X m : MvPolynomial (Fin (S.r + 1)) S.E).IsHomogeneous 1 :=
      (isHomogeneous_C_mul_X _ _).sub (isHomogeneous_C_mul_X _ _)
    have h1 : aeval (0 : S.G.Point K₀).1.rep (C (e0 m) * X l - C (e0 l) * X m) = 0 := by
      rw [aevalIff_14 h0 hF]
      simp only [map_sub, map_mul, aeval_C, aeval_X]
      ring
    have h2 := h _ 1 hF h1
    simp only [map_sub, map_mul, aeval_C, aeval_X, Algebra.algebraMap_self, RingHom.id_apply] at h2
    exact sub_eq_zero.1 h2
  set c := q.1.rep m / e0 m
  have hq : q.1.rep = c • e0 := funext fun l => by
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hm]
    linear_combination hrel l
  have hc : c ≠ 0 := fun hc0 => q.1.rep_nonzero (by rw [hq, hc0, zero_smul])
  have hq' : q.SrcCompatAevalIffTgtData (c • e0) := by rw [← hq]; exact LogForms.Point.repInProof q
  exact LogForms.Point.SrcCompatAevalIffTgtData.ext hq' ((LogForms.Point.repInProof (0 : S.G.Point S.E)).smul hc)

theorem mvPolynomialGtAeval {ζ : Fin (S.r + 1) → K₀} {o : Fin (S.r + 1)}
    (hgen : IntermediateField.adjoin S.E (Set.range ζ) = ⊤) (hζ : ζ o = 1) (Ψ : S.G.Point K₀) :
    ∃ (d : ℕ) (a : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E), (∀ l, (a l).IsHomogeneous d) ∧
      Ψ.SrcCompatAevalIffTgtData fun l => aeval ζ (a l) := by
  classical
  have key : ∀ y : K₀, ∃ p s : MvPolynomial (Fin (S.r + 1)) S.E,
      aeval ζ s ≠ 0 ∧ y * aeval ζ s = aeval ζ p := by
    intro y
    have hy : y ∈ IntermediateField.adjoin S.E (Set.range ζ) := by rw [hgen]; exact IntermediateField.mem_top
    obtain ⟨u, hu, v, hvImpl, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hy
    rw [Algebra.adjoin_range_eq_range_aeval] at hu hvImpl
    obtain ⟨p, rfl⟩ := hu
    obtain ⟨s, rfl⟩ := hvImpl
    by_cases hs : aeval ζ s = 0
    · exact ⟨0, 1, by simp, by simp [hs]⟩
    · exact ⟨p, s, hs, div_mul_cancel₀ _ hs⟩
  choose p s hs hps using fun l => key (Ψ.1.rep l)
  let c : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E := fun l => p l * ∏ m ∈ Finset.univ.erase l, s m
  have hu : ∏ m, aeval ζ (s m) ≠ 0 := Finset.prod_ne_zero_iff.2 fun m _ => hs m
  have hc : Ψ.SrcCompatAevalIffTgtData fun l => aeval ζ (c l) := by
    have h1 := (LogForms.Point.repInProof Ψ).smul hu
    convert h1 using 1
    funext l
    simp only [c, map_mul, map_prod, Pi.smul_apply, smul_eq_mul, ← hps l, mul_assoc]
    rw [← Finset.mul_prod_erase Finset.univ (fun m => aeval ζ (s m)) (Finset.mem_univ l)]
    ring
  set N := Finset.univ.sup fun l => (c l).totalDegree
  have hN : ∀ l, (c l).totalDegree ≤ N := fun l =>
    Finset.le_sup (f := fun l => (c l).totalDegree) (Finset.mem_univ l)
  choose a ha hae using fun l => aevalIdentity_35 (c l) o N (hN l)
  refine ⟨N, a, ha, ?_⟩
  convert hc using 2 with l
  exact hae l K₀ ζ hζ

theorem evalIdentity_235 {Z : S.G.Point K₀} {ζ : Fin (S.r + 1) → K₀} {o : Fin (S.r + 1)} (hZImpl : Z.SrcCompatAevalIffTgtData ζ)
    (hζ : ζ o = 1) {F : MvPolynomial (Fin (S.r + 1)) S.E} {d : ℕ} (hF : F.IsHomogeneous d) (h : aeval ζ F ≠ 0) :
    ∃ p ∈ S.supportMatrix Z, ∃ x, p.SrcCompatAevalIffTgtData x ∧ x o = 1 ∧ eval x F ≠ 0 := by
  classical
  by_contra hcon
  push_neg at hcon
  have hclImpl : S.MvPolynomialIsHomogeneousCondition_8 (S.supportMatrix Z) Z := (S.supportMatrixIffSpecialises Z Z).2 (by intro q e hq h0; exact h0)
  have indepInProof_44 : (X o * F).IsHomogeneous (1 + d) := (isHomogeneous_X _ o).mul hF
  have hvan : ∀ p ∈ S.supportMatrix Z, aeval p.1.rep (X o * F) = 0 := by
    intro p hp
    by_cases hpo : p.1.rep o = 0
    · simp [hpo]
    · have hx : p.SrcCompatAevalIffTgtData ((p.1.rep o)⁻¹ • p.1.rep) := (LogForms.Point.repInProof p).smul (inv_ne_zero hpo)
      have h1 := hcon p hp _ hx (by simp [hpo])
      rw [aevalIff_14 hx indepInProof_44, map_mul, ← evalEqAeval_35 S _ F, h1, mul_zero]
  have h1 := hclImpl (X o * F) _ indepInProof_44 hvan
  rw [aevalIff_14 hZImpl indepInProof_44, map_mul, aeval_X, hζ, one_mul] at h1
  exact h h1

theorem mvPolynomialGtEval_2 {Z : S.G.Point K₀} {ζ : Fin (S.r + 1) → K₀} {o : Fin (S.r + 1)} (hZImpl : Z.SrcCompatAevalIffTgtData ζ)
    (hζ : ζ o = 1) {p : S.G.Point S.E} {x : Fin (S.r + 1) → S.E} (hp : p.SrcCompatAevalIffTgtData x) (hx : x o = 1)
    (hZp : Z.Specialises S.E p) (c : S.G.Point S.E) : ∃ w : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E,
      (Z + S.const K₀ c).SrcCompatAevalIffTgtData (fun l => aeval ζ (w l)) ∧ (p + c).SrcCompatAevalIffTgtData fun l => eval x (w l) := by
  classical
  set y := (-c : S.G.Point S.E).1.rep
  have hy : (-c : S.G.Point S.E).SrcCompatAevalIffTgtData y := LogForms.Point.repInProof _
  obtain ⟨j, l₀, hjl⟩ := S.G.complete S.E p (-c) x y hp hy
  let w : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E := fun l =>
    bind₁ (Sum.elim X fun m => C (y m)) (map (algebraMap S.k S.E) (S.G.law j l))
  have logHeightLeFinrank : ∀ {A : Type} [Field A] [Algebra S.k A] [Algebra S.E A] [IsScalarTower S.k S.E A]
      (z : Fin (S.r + 1) → A) (l : Fin (S.r + 1)),
      aeval z (w l) = aeval (Sum.elim z fun m => algebraMap S.E A (y m)) (S.G.law j l) := by
    intro A _ _ _ _ z l
    have hfunImpl : (fun t => aeval z (Sum.elim X (fun m => C (y m)) t)) = Sum.elim z fun m => algebraMap S.E A (y m) := by
      funext t
      cases t <;> simp
    simp only [w, aeval_bind₁, aeval_map_algebraMap, hfunImpl]
  have hAevalIdentity_41 : ∀ l, eval x (w l) = aeval (Sum.elim x y) (S.G.law j l) := by
    intro l
    (rw [evalEqAeval_35, logHeightLeFinrank]) <;> rfl
  have hc' : (S.const K₀ (-c)).SrcCompatAevalIffTgtData fun m => algebraMap S.E K₀ (y m) :=
    S.G.pointGtHIdentityGt S.homogeneous (IsScalarTower.toAlgHom S.k S.E K₀) hy
  have hNeInProof : aeval (Sum.elim ζ fun m => algebraMap S.E K₀ (y m)) (S.G.law j l₀) ≠ 0 := by
    intro h0
    rw [← logHeightLeFinrank] at h0
    exact hjl (by rw [← hAevalIdentity_41]; exact evalEqZero_9 S hZImpl hp hζ hx hZp h0)
  refine ⟨w, ?_, ?_⟩
  · have h1 : (Z - S.const K₀ (-c)).SrcCompatAevalIffTgtData fun l =>
        aeval (Sum.elim ζ fun m => algebraMap S.E K₀ (y m)) (S.G.law j l) :=
      S.G.sound K₀ Z (S.const K₀ (-c)) _ _ hZImpl hc' j l₀ hNeInProof
    rw [map_neg, sub_neg_eq_add] at h1
    convert h1 using 2 with l
    exact logHeightLeFinrank ζ l
  · have h1 : (p - -c).SrcCompatAevalIffTgtData fun l => aeval (Sum.elim x y) (S.G.law j l) := S.G.sound S.E p (-c) x y hp hy j l₀ hjl
    rw [sub_neg_eq_add] at h1
    convert h1 using 2 with l
    exact hAevalIdentity_41 l

theorem homogeneousGtAeval {Z Ψ : S.G.Point K₀} {ζ : Fin (S.r + 1) → K₀} (hZImpl : Z.SrcCompatAevalIffTgtData ζ) (f : K₀ →ₐ[S.E] K₀)
    {w : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E}
    (hw : (S.G.map S.homogeneous (f.restrictScalars S.k) Z).SrcCompatAevalIffTgtData fun l => aeval ζ (w l))
    {a : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E} {d : ℕ} (ha : ∀ l, (a l).IsHomogeneous d)
    (hΨ : Ψ.SrcCompatAevalIffTgtData fun l => aeval ζ (a l)) :
    (S.G.map S.homogeneous (f.restrictScalars S.k) Ψ).SrcCompatAevalIffTgtData fun l => aeval ζ (bind₁ w (a l)) := by
  have h1 : (S.G.map S.homogeneous (f.restrictScalars S.k) Z).SrcCompatAevalIffTgtData fun l => f (ζ l) :=
    S.G.pointGtHIdentityGt S.homogeneous (f.restrictScalars S.k) hZImpl
  obtain ⟨u, hu, hfu⟩ := LogForms.Point.SrcCompatAevalIffTgtData.existsAlgebraMapRange hw h1
  have h2 : (S.G.map S.homogeneous (f.restrictScalars S.k) Ψ).SrcCompatAevalIffTgtData fun l => f (aeval ζ (a l)) :=
    S.G.pointGtHIdentityGt S.homogeneous (f.restrictScalars S.k) hΨ
  have h3 : ∀ l, f (aeval ζ (a l)) = u ^ d * aeval ζ (bind₁ w (a l)) := by
    intro l
    rw [← aevalIdentity_21 f ζ (a l), hfu, aevalEqAlgebraMap_2 (ha l), aeval_bind₁]
  have h4 := h2.smul (inv_ne_zero (pow_ne_zero d hu))
  convert h4 using 1
  funext l
  rw [Pi.smul_apply, smul_eq_mul, h3, inv_mul_cancel_left₀ (pow_ne_zero d hu)]

end Corollaries.LogCotangent.ArithmeticCondition_23
