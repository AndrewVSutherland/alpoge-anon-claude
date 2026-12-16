module
public import P.EffectiveFaltingsCosets.HypersurfaceApproximation.CorollariesLogCotangentCondition
public import P.EffectiveFaltingsCosets.EffectiveCosetList.GG

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open NumberField Height Module MvPolynomial Arithmetic.V.EffectiveForm

namespace DensGTheory

private theorem monoHp {S : UltrafilterTendstoTendstoCharZero} {g g' : ℕ} {θ : S.k} (h : g ≤ g') (hS : S.GenCardCondition g θ) :
    S.GenCardCondition g' θ := by
  obtain ⟨inst, ⟨h1, ⟨μ, hμ, arithmeticEffectiveForm_60, hHbasis_15⟩, hι, hr, hM, hg, hρ, hc⟩, hL⟩ := hS
  refine ⟨inst, ⟨h1, ⟨μ, hμ, arithmeticEffectiveForm_60.mono h, hHbasis_15⟩, hι.trans h, hr.trans h, hM.trans h, hg.trans h,
    fun i => ?_, fun a b l => ?_⟩, fun j l => ?_⟩
  · obtain ⟨p, hp, hp'⟩ := hρ i
    exact ⟨p, hp.mono h, hp'⟩
  · obtain ⟨p, hp, hp'⟩ := hc a b l
    exact ⟨p, hp.mono h, hp'⟩
  · obtain ⟨p, hp, hp'⟩ := hL j l
    exact ⟨p, hp.mono h, hp'⟩

private theorem exceptionalInProof {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (he : e ≤ e')
    (ht : Exceptional e t) : Exceptional e' t := by
  obtain ⟨H, h0, hb, hH⟩ := ht
  exact ⟨H, h0, hb.mono he, hH⟩

private theorem quotOfSize {τ K : Type} [CommRing K] {e e' : ℕ} {w : τ → K} {t : K} (he : e ≤ e')
    (ht : QuotOfSize e w t) : QuotOfSize e' w t := by
  obtain ⟨a, b, ha, hb, h0, hab⟩ := ht
  exact ⟨a, b, ha.mono he, hb.mono he, h0, hab⟩

private theorem evalEqZero_69 {K L κ : Type} [CommRing K] [CommRing L] {t : κ → K} {c : K} {t' : κ → L}
    {c' : L} (h : Specialises (fun i : Option κ => i.elim c t) fun i => i.elim c' t')
    (R : Polynomial (MvPolynomial κ ℤ)) (hR : R.eval₂ (aeval t).toRingHom c = 0) :
    R.eval₂ (aeval t').toRingHom c' = 0 := by
  let supportEqAlgebraMap : MvPolynomial κ ℤ →+* MvPolynomial (Option κ) ℤ := (rename some).toRingHom
  have key : ∀ {M : Type} [CommRing M] (s : κ → M) (d : M),
      aeval (fun i : Option κ => i.elim d s) (R.eval₂ supportEqAlgebraMap (X none)) =
        R.eval₂ (aeval s).toRingHom d := by
    intro M _ s d
    have e1 : (aeval (fun i : Option κ => i.elim d s)).toRingHom.comp supportEqAlgebraMap =
        (aeval s).toRingHom := RingHom.ext fun p => by
      show aeval _ (rename some p) = aeval s p
      rw [aeval_rename]
      rfl
    calc aeval (fun i : Option κ => i.elim d s) (R.eval₂ supportEqAlgebraMap (X none))
        = (aeval (fun i : Option κ => i.elim d s)).toRingHom (R.eval₂ supportEqAlgebraMap (X none)) := rfl
      _ = R.eval₂ ((aeval (fun i : Option κ => i.elim d s)).toRingHom.comp supportEqAlgebraMap)
            ((aeval (fun i : Option κ => i.elim d s)).toRingHom (X none)) := Polynomial.hom_eval₂ _ _ _ _
      _ = R.eval₂ (aeval s).toRingHom d := by
        rw [e1]
        simp
  have h' := h _ (by rw [key]; exact hR)
  rwa [key] at h'

private def finsuppMapDomain {κ : Type} [Fintype κ] (d : ℕ) (m : κ →₀ ℕ) : κ ⊕ κ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Sum.elim (fun j => m j) fun j => d - m j)

private theorem inlIdentity_30 {κ : Type} [Fintype κ] (d : ℕ) (m : κ →₀ ℕ) (j : κ) : finsuppMapDomain d m (Sum.inl j) = m j :=
  rfl

private theorem inrEqSub {κ : Type} [Fintype κ] (d : ℕ) (m : κ →₀ ℕ) (j : κ) :
    finsuppMapDomain d m (Sum.inr j) = d - m j :=
  rfl

private def evalDistinct_2 {κ : Type} [Fintype κ] (d : ℕ) (f : MvPolynomial κ ℤ) : MvPolynomial (κ ⊕ κ) ℤ :=
  ∑ m ∈ f.support, monomial (finsuppMapDomain d m) (f.coeff m)

private theorem addLeTotalDegree {κ : Type} [Fintype κ] {d : ℕ} {f : MvPolynomial κ ℤ} (hf : f.totalDegree ≤ d)
    {m : κ →₀ ℕ} (hm : m ∈ f.support) : ∑ j, m j ≤ d := by
  have h := (le_totalDegree hm).trans hf
  rwa [Finsupp.sum_fintype _ _ fun _ => rfl] at h

private theorem aevalEqAlgebraMap_5 {κ F : Type} [Fintype κ] [CommRing F] {d : ℕ} {f : MvPolynomial κ ℤ}
    (hf : f.totalDegree ≤ d) (A B u : κ → F) (hAB : ∀ j, A j = B j * u j) :
    aeval (Sum.elim A B) (evalDistinct_2 d f) = (∏ j, B j ^ d) * aeval u f := by
  conv_rhs => rw [f.as_sum]
  rw [evalDistinct_2, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmjImpl : ∀ j, m j ≤ d := fun j =>
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans (addLeTotalDegree hf hm)
  rw [aeval_monomial, aeval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _,
    Finsupp.prod_fintype _ _ fun _ => pow_zero _, Fintype.prod_sum_type]
  simp only [inlIdentity_30, inrEqSub, Sum.elim_inl, Sum.elim_inr, hAB]
  have : (∏ j, (B j * u j) ^ m j) * ∏ j, B j ^ (d - m j) = (∏ j, B j ^ d) * ∏ j, u j ^ m j := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [mul_pow, mul_right_comm, ← pow_add, Nat.add_sub_cancel' (hmjImpl j)]
  rw [this]
  ring

private theorem specialisesGtAeval {ι κ K L : Type} [Field K] [Field L] [Fintype κ] {W : ι → K} {x : ι → L}
    (hWx : Specialises W x) (a b : κ → MvPolynomial ι ℤ) (w : κ → K) (hb : ∀ j, aeval x (b j) ≠ 0)
    (hw : ∀ j, aeval W (b j) * w j = aeval W (a j)) :
    Specialises w fun j => aeval x (a j) / aeval x (b j) := by
  intro f hf
  have hcomp : ∀ {M : Type} [CommRing M] (v : ι → M), aeval v (aeval (Sum.elim a b) (evalDistinct_2 f.totalDegree f)) =
      aeval (Sum.elim (fun j => aeval v (a j)) fun j => aeval v (b j)) (evalDistinct_2 f.totalDegree f) := by
    intro M _ v
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    exact congrArg (fun g => aeval g (evalDistinct_2 f.totalDegree f)) (funext fun n => by cases n <;> rfl)
  have hW : aeval W (aeval (Sum.elim a b) (evalDistinct_2 f.totalDegree f)) = 0 := by
    rw [hcomp, aevalEqAlgebraMap_5 le_rfl _ _ w fun j => (hw j).symm, hf, mul_zero]
  have hx := hWx _ hW
  rw [hcomp, aevalEqAlgebraMap_5 le_rfl _ _ (fun j => aeval x (a j) / aeval x (b j)) fun j => by
    have := hb j
    field_simp] at hx
  exact (mul_eq_zero.1 hx).resolve_left (Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (hb j))

private theorem subEqZeroEq_2 {τ K L : Type} [CommRing K] [CommRing L] {w : τ → K} {w' : τ → L}
    (h : Specialises w w') {i j : τ} (hij : w i = w j) : w' i = w' j := by
  have h' := h (X i - X j) (by simp [hij])
  simpa [sub_eq_zero] using h'

end DensGTheory

open DensGTheory GPointConditionCondition_2 in
theorem logHeightLeFinrank_38 {G : ℕ → ℕ} (hG : ValuationCondition G) (hT : BallEtaleSizedIteratesData G) (hBallMembership_3 : PointCondition_2 G) (hTSubsetIcc : PointSupportMatrixCondition G)
    (hTsubH : CharZeroLamCondition G) (S : UltrafilterTendstoTendstoCharZero) (hΛ : ∀ b, S.ω.Λ b = ∅) {m : ℕ} {θ : S.k} (hS : S.GenCardCondition m θ)
    (K : Type) [Field K] [Algebra S.k K] (o₁ : Fin (S.r + 1)) (ζ : Fin (S.r + 1) → K)
    (hgen : S.ω.IntermediateFieldAdjoinCondition_4 o₁ ζ) {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] {P : S.G.Point Ω} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω}
    {C : IntermediateField S.E Ω} (Γ : S.CharZeroPointLamGData (G m) θ P o ξ C) (F : Type) [Field F] [NumberField F]
    [Algebra S.k F] (x : Fin (S.r + 1) → F)
    (hspec : Specialises (fun i : Option (Fin (S.r + 1)) => i.elim (algebraMap S.k Ω θ) ξ)
      fun i => i.elim (algebraMap S.k F θ) x)
    (hAevalNeZero_3 : ∀ h : MvPolynomial (Option (Fin (S.r + 1))) ℤ, Bounded (G^[50] m) h →
      aeval (fun i : Option (Fin (S.r + 1)) => i.elim (algebraMap S.k Ω θ) ξ) h ≠ 0 →
        aeval (fun i : Option (Fin (S.r + 1)) => i.elim (algebraMap S.k F θ) x) h ≠ 0)
    (t : Ω) (ht : t = algebraMap S.k Ω θ ∨ (∃ i, t = algebraMap C Ω (Γ.u i)) ∨ ∃ i b, t = algebraMap S.E Ω (Γ.lam i b))
    (a b : MvPolynomial (Option (Fin (S.r + 1))) ℤ) (ha : Bounded (G^[5] m) a) (hb : Bounded (G^[5] m) b)
    (hbW : aeval (fun i : Option (Fin (S.r + 1)) => i.elim (algebraMap S.k Ω θ) ξ) b ≠ 0)
    (aevalInProof_100 : aeval (fun i : Option (Fin (S.r + 1)) => i.elim (algebraMap S.k Ω θ) ξ) b * t =
      aeval (fun i : Option (Fin (S.r + 1)) => i.elim (algebraMap S.k Ω θ) ξ) a) :
    logHeight₁ (aeval (fun i : Option (Fin (S.r + 1)) => i.elim (algebraMap S.k F θ) x) a /
        aeval (fun i : Option (Fin (S.r + 1)) => i.elim (algebraMap S.k F θ) x) b) ≤
      (G^[30] (m + finrank ℚ F) : ℝ) * (1 + Real.log |(discr F : ℝ)|) := by
  classical
  obtain ⟨hlt, -, -, hiterImpl, hsum, -⟩ := iterateSuccPos G hG
  haveI : IsScalarTower S.k C Ω := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply S.k S.E Ω, IsScalarTower.algebraMap_apply S.k S.E C,
      ← IsScalarTower.algebraMap_apply S.E C Ω]
  haveI : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  letI : Algebra F Ω := (IsAlgClosed.lift (M := Ω) (R := ℚ) (S := F)).toRingHom.toAlgebra
  have hMonoHpIdentity : S.GenCardCondition (G m) θ := monoHp (hlt m).le hS
  obtain ⟨K₀, _, _, _, _, Z, finiteIndexInProof_14, isOfFinOrderInProof_8, T₀, hZImpl, hZu⟩ := hBallMembership_3 S m θ hS K o₁ ζ hgen
  obtain ⟨N, n, finiteIndexInProof_20, y, hNle, hy, hint⟩ := hTSubsetIcc S (G m) θ hMonoHpIdentity K₀ Z finiteIndexInProof_14 isOfFinOrderInProof_8 T₀ hZImpl hZu Ω C P o ξ Γ
  have hN : 0 < N := by
    obtain ⟨j, -⟩ := hint ⊤ (fun _ => ValuationSubring.mem_top _)
      ⟨o, Γ.mvPolynomialInProof_35.1, by rw [Γ.mvPolynomialInProof_35.2.1]; exact one_ne_zero, fun _ => ValuationSubring.mem_top _⟩
    exact j.pos
  obtain ⟨hLe_96, hDerivation_15, hDerivation_14⟩ := derivationInProof_30 S C Γ hN n finiteIndexInProof_20 y (fun j => (hy j).1) (fun j => (hy j).2.2.2.2)
  have h13 : G m ≤ G^[3] m := hiterImpl 1 3 m m (by norm_num) le_rfl
  have h23 : G (G m) ≤ G^[3] m := hiterImpl 2 3 m m (by norm_num) le_rfl
  have depCondition_6 : G m ≤ G^[4] m := hiterImpl 1 4 m m (by norm_num) le_rfl
  have zModCastHom_3 : G (G m) ≤ G^[4] m := hiterImpl 2 4 m m (by norm_num) le_rfl
  have depInProof_131 : G m ≤ G^[5] m := hiterImpl 1 5 m m (by norm_num) le_rfl
  have hPowEqPowLePowRight_2 : G (G^[4] m) ≤ G^[5] m := (Function.iterate_succ_apply' G 4 m).symm.le
  have hMeasurableConstIdentity : 1 ≤ G^[2] m := (Nat.zero_lt_of_lt (hlt m)).trans_le (hiterImpl 1 2 m m (by norm_num) le_rfl)
  have hPowEqHiter_2 : G^[5] m ≤ G^[50] m := hiterImpl 5 50 m m (by norm_num) le_rfl
  have hr1 : S.r + 1 ≤ m := by
    obtain ⟨_, hdata, -⟩ := hS
    exact hdata.2.2.2.1
  have hg1 : S.ω.g ≤ m := by
    obtain ⟨_, hdata, -⟩ := hS
    exact hdata.2.2.2.2.2.1
  have hcard3 : Γ.a + N + Γ.p ≤ G^[3] m := by
    have h1 : Γ.a + Γ.p ≤ G^[2] m := (by have := Γ.card; omega : Γ.a + Γ.p ≤ G m).trans
      (hiterImpl 1 2 m m (by norm_num) le_rfl)
    have h3 : Γ.a + Γ.p + N ≤ G^[3] m := (hsum 2 m (Γ.a + Γ.p) N h1 hNle).1
    omega
  have hu : AlgebraicIndependent ℚ Γ.u :=
    AlgebraicIndependent.of_comp (algebraMap C Ω).toRatAlgHom
      (Γ.basis.1.comp Sum.inl Sum.inl_injective)
  obtain ⟨hh, coneInProof_47, hLogHeightIdentity, hFInProof_5⟩ := hTsubH S (G^[3] m) θ (monoHp ((hlt m).le.trans h13) hS) C Γ.a N Γ.p Γ.u n finiteIndexInProof_20
    (fun i => y i.1 i.2) (fun i => Γ.lam i.1 i.2) _ hN hcard3 hu
    (fun i => ((hy i.1).2.2.2.1 i.2).1.mono h23) (fun i => exceptionalInProof h13 (Γ.hExceptionalGtLam i.1 i.2).1)
    (fun j => ⟨(hy j).1, ((hy j).2.1).trans h23, (hy j).2.2.1, fun D i => hLe_96 j D i⟩) hDerivation_15
  let v : Fin Γ.a ⊕ Γ.T → Ω := Sum.elim (fun i => algebraMap C Ω (Γ.u i)) fun t : Γ.T => ξ t
  let EB : FieldCharZeroCharZeroQuotData := { K := Ω, τ := Fin Γ.a ⊕ Γ.T, y := v, indep := Γ.basis.1 }
  have hCardinalEqCard : Fintype.card (Fin Γ.a ⊕ Γ.T) ≤ G^[4] m := by
    have hT : Γ.T.card ≤ S.r + 1 := by simpa using Γ.T.card_le_univ
    have := Γ.card
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]
    omega
  set W : Option (Fin (S.r + 1)) → Ω := fun i => i.elim (algebraMap S.k Ω θ) ξ
  set algebraMapIdentity_13 : Option (Fin (S.r + 1)) → F := fun i => i.elim (algebraMap S.k F θ) x
  have hFamEqBy : EB.FamImpl (G^[4] m) W := by
    refine ⟨hCardinalEqCard, ?_, fun i => ?_⟩
    · rw [Fintype.card_option, Fintype.card_fin]
      have := hlt m
      omega
    · rcases i with _ | l
      · exact (S.algOfSizeAlgebraMap hS v).mono (((hlt m).le.trans depCondition_6))
      · exact (Γ.size l).mono depCondition_6
  let W' : Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) → C :=
    fun i => i.elim (algebraMap S.k C θ) (Sum.elim (fun i => algebraMap S.E C (Γ.lam i.1 i.2)) fun i => y i.1 i.2)
  let mvPolynomialEqEval_3 : Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ Fin Γ.a → Ω :=
    Sum.elim (fun i => algebraMap C Ω (W' i)) fun i => algebraMap C Ω (Γ.u i)
  have hquot : ∀ q, QuotOfSize (G^[5] m) W (mvPolynomialEqEval_3 q) := by
    rintro ((_ | (⟨i, c⟩ | ⟨j, l⟩)) | i)
    · refine ⟨X none, 1, ((boundedDegree_2 (Option (Fin (S.r + 1))) (Option (Fin (S.r + 1))) 0 0 0 0).2.2.1 none).mono
        (hMeasurableConstIdentity.trans (hiterImpl 2 5 m m (by norm_num) le_rfl)), ?_, by simp, ?_⟩
      · simpa using (boundedDegree_2 (Option (Fin (S.r + 1))) (Option (Fin (S.r + 1))) (G^[5] m) 0 0 0).2.2.2.1 1
          (by simp [Nat.one_le_two_pow])
      · simp only [map_one, one_mul, aeval_X]
        exact (IsScalarTower.algebraMap_apply S.k C Ω θ).symm
    · have e : mvPolynomialEqEval_3 (Sum.inl (some (Sum.inl (i, c)))) = algebraMap S.E Ω (Γ.lam i c) :=
        (IsScalarTower.algebraMap_apply S.E C Ω _).symm
      rw [e]
      exact quotOfSize depInProof_131 (Γ.hExceptionalGtLam i c).2
    · exact quotOfSize hPowEqPowLePowRight_2 (hT.1.2.2.2.2.1 EB (G^[4] m) _ W _ hFamEqBy
        ((algOfSizeGtAlgebraMap _ ((hy j).2.2.2.1 l).1).mono zModCastHom_3) ((hy j).2.2.2.1 l).2)
    · exact quotOfSize depInProof_131 (Γ.quot i)
  choose matrixInProof_10 rNeEval hqa hqb hPolynomialDistinct_2 hQEqAeval using hquot
  let wt : Option (Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ Fin Γ.a) → Ω :=
    fun q => q.elim t mvPolynomialEqEval_3
  let topEqLam : Option (Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ Fin Γ.a) →
    MvPolynomial (Option (Fin (S.r + 1))) ℤ := fun q => q.elim a matrixInProof_10
  let dens : Option (Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ Fin Γ.a) →
    MvPolynomial (Option (Fin (S.r + 1))) ℤ := fun q => q.elim b rNeEval
  have hBoundedDegreeEqBy_6 : ∀ q, Bounded (G^[5] m) (topEqLam q) ∧ Bounded (G^[5] m) (dens q) := by
    rintro (_ | q)
    · exact ⟨ha, hb⟩
    · exact ⟨hqa q, hqb q⟩
  have hbW' : ∀ q, aeval W (dens q) ≠ 0 := by
    rintro (_ | q)
    · exact hbW
    · exact hPolynomialDistinct_2 q
  have hwt : ∀ q, aeval W (dens q) * wt q = aeval W (topEqLam q) := by
    rintro (_ | q)
    · exact aevalInProof_100
    · exact hQEqAeval q
  have hbx : ∀ q, aeval algebraMapIdentity_13 (dens q) ≠ 0 := fun q => hAevalNeZero_3 _ ((hBoundedDegreeEqBy_6 q).2.mono hPowEqHiter_2) (hbW' q)
  let arithmeticSearchHeights : Option (Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ Fin Γ.a) → F :=
    fun q => aeval algebraMapIdentity_13 (topEqLam q) / aeval algebraMapIdentity_13 (dens q)
  have hSpecialisesEqHspec : Specialises wt arithmeticSearchHeights := specialisesGtAeval hspec topEqLam dens wt hbx hwt
  have hsub : ∀ {ι₀ : Type} (e : ι₀ → Option (Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ Fin Γ.a)),
      Specialises (wt ∘ e) (arithmeticSearchHeights ∘ e) := by
    intro ι₀ e f hf
    have h := hSpecialisesEqHspec (rename e f) (by rw [aeval_rename]; exact hf)
    rwa [aeval_rename] at h
  have hCardIdentity_8 : Fintype.card (Option (Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ Fin Γ.a)) ≤
      G^[6] m := by
    have hp : Γ.p ≤ G m := by have := Γ.card; omega
    have hCardEqBy_11 : S.ω.g ≤ G m := hg1.trans (hlt m).le
    have h1 : Γ.p * S.ω.g ≤ G^[2] m := (hsum 1 m Γ.p S.ω.g hp hCardEqBy_11).2.1
    have hr2Impl : S.r + 1 ≤ G^[2] m := hr1.trans ((hlt m).le.trans (hiterImpl 1 2 m m (by norm_num) le_rfl))
    have h2 : N * (S.r + 1) ≤ G^[3] m := (hsum 2 m N (S.r + 1) hNle hr2Impl).2.1
    have h3 : Γ.p * S.ω.g + N * (S.r + 1) ≤ G^[4] m :=
      (hsum 3 m _ _ (h1.trans (hiterImpl 2 3 m m (by norm_num) le_rfl)) h2).1
    have ha' : Γ.a + (S.r + 1) + 1 ≤ G^[4] m := by
      have hca := Γ.card
      have := (hsum 1 m (Γ.a + (S.r + 1)) 1 (show Γ.a + (S.r + 1) ≤ G m by omega) ((Nat.zero_lt_of_lt (hlt m)))).1
      exact this.trans (hiterImpl 2 4 m m (by norm_num) le_rfl)
    have h5 : Γ.p * S.ω.g + N * (S.r + 1) + (Γ.a + (S.r + 1) + 1) ≤ G^[5] m := (hsum 4 m _ _ h3 ha').1
    simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
    have hPowEqLeTrans_6 : G^[5] m ≤ G^[6] m := hiterImpl 5 6 m m (by norm_num) le_rfl
    linarith
  have hM : ∀ g'', g'' ≤ G^[6] m → G (G^[5] m + g'' + Fintype.card
      (Option (Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ Fin Γ.a))) ≤ G^[50] m := by
    intro g'' memComplSingletonIff_7
    have h6Impl := (hsum 6 m _ _ (hiterImpl 5 6 m m (by norm_num) le_rfl) memComplSingletonIff_7).1
    have h7 := (hsum 7 m _ _ h6Impl (hCardIdentity_8.trans (hiterImpl 6 7 m m (by norm_num) le_rfl))).1
    calc _ ≤ G (G^[8] m) := hG.1 h7
      _ = G^[9] m := (Function.iterate_succ_apply' G 8 m).symm
      _ ≤ G^[50] m := hiterImpl 9 50 m m (by norm_num) le_rfl
  have hNeInProof : ∀ (f : MvPolynomial (Option (Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ Fin Γ.a)) ℤ)
      (g'' : ℕ), g'' ≤ G^[6] m → Bounded g'' f → aeval wt f ≠ 0 → aeval arithmeticSearchHeights f ≠ 0 :=
    fun f g'' hg hf hfw => aevalNeZero_14 hG (hM g'' hg) W algebraMapIdentity_13 hAevalNeZero_3 topEqLam dens hBoundedDegreeEqBy_6 wt hbW' hwt f hf hfw
  let x' : Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) → F := fun i => arithmeticSearchHeights (some (Sum.inl i))
  have hSpecialisesEqBy : Specialises W' x' := by
    intro f hf
    have h := hSpecialisesEqHspec (rename (some ∘ Sum.inl) f) (by
      rw [aeval_rename]
      change aeval (algebraMap C Ω ∘ W') f = 0
      rw [aeval_algebraMap_apply, hf, map_zero])
    rwa [aeval_rename] at h
  have dualCondition_5 : G (G^[3] m) ≤ G^[5] m := by
    rw [← Function.iterate_succ_apply' G 3 m]
    exact hiterImpl 4 5 m m (by norm_num) le_rfl
  have hAevalDistinct_7 : aeval x' hh ≠ 0 := by
    have h := hNeInProof (rename (some ∘ Sum.inl) hh) (G (G^[3] m)) (dualCondition_5.trans (hiterImpl 5 6 m m (by norm_num) le_rfl))
      (coneInProof_47.rename _) (by
        rw [aeval_rename]
        change aeval (algebraMap C Ω ∘ W') hh ≠ 0
        rw [aeval_algebraMap_apply]
        exact fun h => hLogHeightIdentity ((map_eq_zero_iff _ (algebraMap C Ω).injective).1 h))
    rwa [aeval_rename] at h
  have hInrEqBy_3 : ∀ w ∉ (∅ : Finset (FinitePlace F)),
      ∃ j, GCondition_3 S.ω.Λ w fun l => x' (some (.inr (j, l))) := by
    intro w _
    refine ⟨⟨0, hN⟩, ?_⟩
    have h1 : x' (some (.inr (⟨0, hN⟩, finiteIndexInProof_20 ⟨0, hN⟩))) = 1 := by
      have h := hSpecialisesEqBy (X (some (.inr (⟨0, hN⟩, finiteIndexInProof_20 ⟨0, hN⟩))) - 1) (by
        simp only [map_sub, aeval_X, map_one]
        exact sub_eq_zero.2 (hy ⟨0, hN⟩).2.2.1.2.1)
      simpa [sub_eq_zero] using h
    obtain ⟨l, -, hl⟩ := Finset.exists_max_image Finset.univ
      (fun l => w (x' (some (.inr (⟨0, hN⟩, l))))) Finset.univ_nonempty
    refine ⟨l, hΛ l, fun h0 => ?_, fun l' => hl l' (Finset.mem_univ _)⟩
    have h0Impl : x' (some (.inr (⟨0, hN⟩, l))) = 0 := h0
    have h2 := hl (finiteIndexInProof_20 ⟨0, hN⟩) (Finset.mem_univ _)
    rw [h1, h0Impl, map_one, map_zero] at h2
    norm_num at h2
  have hbound := hFInProof_5 F x' hSpecialisesEqBy hAevalDistinct_7 ∅ hInrEqBy_3
  rw [Finset.sum_empty, mul_zero, zero_add] at hbound
  set d := finrank ℚ F
  have hD : (1 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)| := by
    have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
    linarith [Real.log_nonneg h1]
  have hPowEqHiter : d ≤ G^[5] (m + d) := (by omega : d ≤ m + d).trans (hiterImpl 0 5 (m + d) (m + d) (by norm_num) le_rfl)
  have differentiableAtInProof_33 : G (G^[3] m + d) ≤ G^[5] (m + d) := by
    have h3 : G^[3] m ≤ G^[3] (m + d) := hiterImpl 3 3 m (m + d) le_rfl (by omega)
    have hD3EqAdd : d ≤ G^[3] (m + d) := (by omega : d ≤ m + d).trans (hiterImpl 0 3 (m + d) (m + d) (by norm_num) le_rfl)
    have h4 := (hsum 3 (m + d) _ _ h3 hD3EqAdd).1
    exact (hsum 4 (m + d) _ _ h4 h4).2.2.2.2.2
  have hB : ∀ i, logHeight₁ (x' i) ≤ (G (G^[3] m + d) : ℝ) * (1 + Real.log |(discr F : ℝ)|) := fun i =>
    (Finset.single_le_sum (fun j _ => Height.zero_le_logHeight₁ (x' j)) (Finset.mem_univ i)).trans hbound
  have hLogBound_110 : (G (G^[3] m + d) : ℝ) * (1 + Real.log |(discr F : ℝ)|) ≤
      (G^[30] (m + d) : ℝ) * (1 + Real.log |(discr F : ℝ)|) := by
    refine mul_le_mul_of_nonneg_right ?_ (by linarith)
    exact_mod_cast differentiableAtInProof_33.trans (hiterImpl 5 30 (m + d) (m + d) (by norm_num) le_rfl)
  have heq : ∀ q q', wt q = wt q' → arithmeticSearchHeights q = arithmeticSearchHeights q' := fun q q' h => subEqZeroEq_2 hSpecialisesEqHspec h
  show logHeight₁ (arithmeticSearchHeights none) ≤ _
  rcases ht with rfl | ⟨i, rfl⟩ | ⟨i, c, rfl⟩
  · rw [heq none (some (Sum.inl none)) (IsScalarTower.algebraMap_apply S.k C Ω θ)]
    exact (hB none).trans hLogBound_110
  swap
  · rw [heq none (some (Sum.inl (some (Sum.inl (i, c))))) (IsScalarTower.algebraMap_apply S.E C Ω (Γ.lam i c))]
    exact (hB _).trans hLogBound_110
  ·
    rw [heq none (some (Sum.inr i)) rfl]
    let mvPolynomialInProof_12 : Fin N × Fin (S.r + 1) → Option (Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ Fin Γ.a) :=
      fun q => some (Sum.inl (some (Sum.inr q)))
    have hCardEqBy_54 : Γ.a + Fintype.card (Fin N × Fin (S.r + 1)) + 1 ≤ G^[4] m := by
      have hr2Impl : S.r + 1 ≤ G^[2] m := hr1.trans ((hlt m).le.trans (hiterImpl 1 2 m m (by norm_num) le_rfl))
      have h2 : N * (S.r + 1) ≤ G^[3] m := (hsum 2 m N (S.r + 1) hNle hr2Impl).2.1
      have hca := Γ.card
      have ha' : Γ.a + 1 ≤ G^[3] m :=
        ((hsum 1 m Γ.a 1 (show Γ.a ≤ G m by omega) (Nat.zero_lt_of_lt (hlt m))).1).trans
          (hiterImpl 2 3 m m (by norm_num) le_rfl)
      have h4 : N * (S.r + 1) + (Γ.a + 1) ≤ G^[4] m := (hsum 3 m _ _ h2 ha').1
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      linarith
    obtain ⟨carrierInProof_21, hDens, hDens_2, aevalInProof_82⟩ := aevalEqZero_40 hT.1 hG (E := S.E) Γ.u hu
      (fun q : Fin N × Fin (S.r + 1) => y q.1 q.2) hCardEqBy_54
      (fun q => ((hy q.1).2.2.2.1 q.2).1.mono zModCastHom_3) (fun D hD => hDerivation_14 D fun j l => hD (j, l)) i
    have hExpIdentity_16 : G (G (G^[4] m)) ≤ G^[6] m := by
      rw [← Function.iterate_succ_apply' G 4 m, ← Function.iterate_succ_apply' G 5 m]
    have hAbcStatementBound : AbcStatement.ht (arithmeticSearchHeights (some (Sum.inr i))) ≤
        G (G (G (G^[4] m))) * (1 + ∑ q, AbcStatement.ht (arithmeticSearchHeights (mvPolynomialInProof_12 q))) := by
      refine hT.2.2.2.2.2.2.1 _ F _ (fun q => arithmeticSearchHeights (mvPolynomialInProof_12 q)) _ carrierInProof_21 hDens ?_ ?_
      · obtain ⟨k, hk⟩ := hDens_2
        refine ⟨k, ?_⟩
        have h := hNeInProof (rename mvPolynomialInProof_12 (carrierInProof_21.coeff k)) _ hExpIdentity_16 ((hDens.2 k).rename _) (by
          rw [aeval_rename]
          change aeval (algebraMap C Ω ∘ fun q : Fin N × Fin (S.r + 1) => y q.1 q.2) _ ≠ 0
          rw [aeval_algebraMap_apply]
          exact fun h => hk ((map_eq_zero_iff _ (algebraMap C Ω).injective).1 h))
        rwa [aeval_rename] at h
      · have mvPowerSeriesPderiv := eval₂_map (algebraMap C Ω) (fun q : Fin N × Fin (S.r + 1) => y q.1 q.2) carrierInProof_21 (Γ.u i) aevalInProof_82
        have hs := hsub (fun o : Option (Fin N × Fin (S.r + 1)) => o.elim (some (Sum.inr i)) mvPolynomialInProof_12)
        rw [show wt ∘ (fun o : Option (Fin N × Fin (S.r + 1)) => o.elim (some (Sum.inr i)) mvPolynomialInProof_12) =
            fun o => o.elim (wt (some (Sum.inr i))) (wt ∘ mvPolynomialInProof_12) from funext fun o => by cases o <;> rfl,
          show arithmeticSearchHeights ∘ (fun o : Option (Fin N × Fin (S.r + 1)) => o.elim (some (Sum.inr i)) mvPolynomialInProof_12) =
            fun o => o.elim (arithmeticSearchHeights (some (Sum.inr i))) (arithmeticSearchHeights ∘ mvPolynomialInProof_12) from funext fun o => by cases o <;> rfl] at hs
        exact evalEqZero_69 hs carrierInProof_21 mvPowerSeriesPderiv
    have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
    have hdl : ∀ z : F, logHeight₁ z = (d : ℝ) * AbcStatement.ht z := fun z => by
      show _ = (d : ℝ) * (logHeight₁ z / d)
      field_simp
    have hY : (d : ℝ) * ∑ q, AbcStatement.ht (arithmeticSearchHeights (mvPolynomialInProof_12 q)) ≤ (G (G^[3] m + d) : ℝ) * (1 + Real.log |(discr F : ℝ)|) := by
      have e4 : (d : ℝ) * ∑ q, AbcStatement.ht (arithmeticSearchHeights (mvPolynomialInProof_12 q)) = ∑ q, logHeight₁ (x' (some (Sum.inr q))) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun q _ => (hdl _).symm
      have hHeightEqBy_5 : ∑ q, logHeight₁ (x' (some (Sum.inr q))) ≤ ∑ j, logHeight₁ (x' j) := by
        rw [Fintype.sum_option, Fintype.sum_sum_type]
        have h1 := Height.zero_le_logHeight₁ (x' none)
        have h2 : 0 ≤ ∑ c, logHeight₁ (x' (some (Sum.inl c))) :=
          Finset.sum_nonneg fun _ _ => Height.zero_le_logHeight₁ _
        linarith
      rw [e4]
      exact hHeightEqBy_5.trans hbound
    have h7 : G (G (G (G^[4] m))) ≤ G^[7] (m + d) := by
      rw [← Function.iterate_succ_apply' G 4 m, ← Function.iterate_succ_apply' G 5 m,
        ← Function.iterate_succ_apply' G 6 m]
      exact hiterImpl 7 7 m (m + d) le_rfl (by omega)
    have hPowIdentity_963 : d + G (G^[3] m + d) ≤ G^[7] (m + d) :=
      ((hsum 5 (m + d) _ _ hPowEqHiter differentiableAtInProof_33).1).trans (hiterImpl 6 7 (m + d) (m + d) (by norm_num) le_rfl)
    have hprodImpl : G (G (G (G^[4] m))) * (d + G (G^[3] m + d)) ≤ G^[30] (m + d) :=
      ((hsum 7 (m + d) _ _ h7 hPowIdentity_963).2.1).trans (hiterImpl 8 30 (m + d) (m + d) (by norm_num) le_rfl)
    have hIdealEqFinrank : ((G (G (G (G^[4] m))) : ℕ) : ℝ) * ((d : ℝ) + G (G^[3] m + d)) ≤ G^[30] (m + d) := by
      exact_mod_cast hprodImpl
    set L := 1 + Real.log |(discr F : ℝ)|
    set impLieMem : ℝ := ((G (G (G (G^[4] m))) : ℕ) : ℝ)
    have hCastNonnegIdentity_48 : 0 ≤ impLieMem := Nat.cast_nonneg _
    have hd0Impl : (0 : ℝ) ≤ d := Nat.cast_nonneg _
    calc logHeight₁ (arithmeticSearchHeights (some (Sum.inr i))) = (d : ℝ) * AbcStatement.ht (arithmeticSearchHeights (some (Sum.inr i))) := hdl _
      _ ≤ (d : ℝ) * (impLieMem * (1 + ∑ q, AbcStatement.ht (arithmeticSearchHeights (mvPolynomialInProof_12 q)))) := mul_le_mul_of_nonneg_left hAbcStatementBound hd0Impl
      _ = impLieMem * ((d : ℝ) + (d : ℝ) * ∑ q, AbcStatement.ht (arithmeticSearchHeights (mvPolynomialInProof_12 q))) := by ring
      _ ≤ impLieMem * ((d : ℝ) * L + (G (G^[3] m + d) : ℝ) * L) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ hY) hCastNonnegIdentity_48
        nlinarith
      _ = (impLieMem * ((d : ℝ) + G (G^[3] m + d))) * L := by ring
      _ ≤ (G^[30] (m + d) : ℝ) * L := mul_le_mul_of_nonneg_right hIdealEqFinrank (by linarith)

end Corollaries.LogCotangent
