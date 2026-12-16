module
public import P.ThetaNullHeights.SizedThetaPresentations.ConeLift
public import P.ThetaNullHeights.SizedThetaPresentations.AddSubmonoidIsOpenIsOpenAnalyticOn
import P.EffectiveFunctionFields.DivisorialForms.BoundedDegree

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.SizedThetaPresentations

open MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.EffectiveAlgebra Arithmetic.CharZeroOpensCondition Arithmetic.MatrixConditionSubmonoidSingleData Arithmetic.AbelianHeights Fintype
open scoped Nat

variable {g M : ℕ}

private theorem smoothInProof_17 {A₁ A₂ B₁ B₂ : Type} [CommRing A₁] [CommRing A₂] [CommRing B₁] [CommRing B₂]
    [Algebra A₁ B₁] [Algebra A₂ B₂] (e : A₁ ≃+* A₂) (f : B₁ ≃+* B₂)
    (hf : ∀ a, f (algebraMap A₁ B₁ a) = algebraMap A₂ B₂ (e a)) [Algebra.Smooth A₁ B₁] :
    Algebra.Smooth A₂ B₂ := by
  let _ : Algebra A₂ A₁ := e.symm.toRingHom.toAlgebra
  let _ : Algebra A₂ B₁ := ((algebraMap A₁ B₁).comp e.symm.toRingHom).toAlgebra
  have : IsScalarTower A₂ A₁ B₁ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let e' : A₂ ≃ₐ[A₂] A₁ := AlgEquiv.ofRingEquiv (f := e.symm) fun _ => rfl
  have : Algebra.Smooth A₂ A₁ :=
    { formallySmooth := Algebra.FormallySmooth.of_equiv e'
      finitePresentation := Algebra.FinitePresentation.equiv e' }
  have : Algebra.Smooth A₂ B₁ := Algebra.Smooth.comp A₂ A₁ B₁
  exact Algebra.Smooth.of_equiv (AlgEquiv.ofRingEquiv (f := f) fun a => by
    change f (algebraMap A₁ B₁ (e.symm a)) = _
    rw [hf, RingEquiv.apply_symm_apply])

private theorem smoothAdjoin_3 {K A₁ A₂ : Type} [Field K] [CommRing A₁] [CommRing A₂] [Algebra A₁ K]
    [Algebra A₂ K] (h₁ : Function.Injective (algebraMap A₁ K)) (h₂ : Function.Injective (algebraMap A₂ K))
    (hr : ∀ x : K, (∃ a, algebraMap A₁ K a = x) ↔ ∃ b, algebraMap A₂ K b = x) (S : Set K)
    (hs : Algebra.Smooth A₁ (Algebra.adjoin A₁ S)) : Algebra.Smooth A₂ (Algebra.adjoin A₂ S) := by
  choose toB toBAlgebraMap using fun a : A₁ => (hr (algebraMap A₁ K a)).1 ⟨a, rfl⟩
  choose toA toAAlgebraMap using fun b : A₂ => (hr (algebraMap A₂ K b)).2 ⟨b, rfl⟩
  let e : A₁ ≃+* A₂ :=
    { toFun := toB
      invFun := toA
      left_inv := fun a => h₁ (by rw [toAAlgebraMap, toBAlgebraMap])
      right_inv := fun b => h₂ (by rw [toBAlgebraMap, toAAlgebraMap])
      map_mul' := fun a b => h₂ (by rw [toBAlgebraMap, map_mul, map_mul, toBAlgebraMap, toBAlgebraMap])
      map_add' := fun a b => h₂ (by rw [toBAlgebraMap, map_add, map_add, toBAlgebraMap, toBAlgebraMap]) }
  have hR : Set.range (algebraMap A₁ K) = Set.range (algebraMap A₂ K) := Set.ext fun y => hr y
  have hS : ∀ x : K, x ∈ Algebra.adjoin A₁ S ↔ x ∈ Algebra.adjoin A₂ S := fun x => by
    rw [Algebra.mem_adjoin_iff, Algebra.mem_adjoin_iff, hR]
  let f : Algebra.adjoin A₁ S ≃+* Algebra.adjoin A₂ S :=
    { toFun := fun x => ⟨x, (hS x).1 x.2⟩
      invFun := fun x => ⟨x, (hS x).2 x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  exact smoothInProof_17 e f fun a => Subtype.ext (toBAlgebraMap a).symm

private theorem aevalMemSubring {σ K : Type} [CommRing K] (v : σ → K) (F : MvPolynomial σ ℤ) :
    aeval v F ∈ Subring.closure (Set.range v) := by
  induction F using MvPolynomial.induction_on with
  | C n => rw [aeval_C, algebraMap_int_eq, eq_intCast]; exact intCast_mem _ n
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (Subring.subset_closure ⟨i, rfl⟩)

private theorem aevalIdentity_571 (T : ConeConeFrameData g M) (F : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ) :
    fractionRingSubalgebraOpens g (T.ρ F) = aeval (fun l => fractionRingSubalgebraOpens g (T.ρ (X l))) F := by
  have h : (fractionRingSubalgebraOpens g).comp T.ρ =
      (aeval fun l => fractionRingSubalgebraOpens g (T.ρ (X l)) : MvPolynomial _ ℤ →ₐ[ℤ] SubalgebraOpensCarrier g).toRingHom :=
    MvPolynomial.ringHom_ext (fun n => RingHom.congr_fun (RingHom.ext_int (((fractionRingSubalgebraOpens g).comp T.ρ).comp C)
      ((aeval fun l => fractionRingSubalgebraOpens g (T.ρ (X l)) : MvPolynomial _ ℤ →ₐ[ℤ] SubalgebraOpensCarrier g).toRingHom.comp C)) n)
      (fun l => (aeval_X (fun l => fractionRingSubalgebraOpens g (T.ρ (X l))) l).symm)
  exact RingHom.congr_fun h F

private theorem algOfSize {τ K : Type} [CommRing K] {y : τ → K} {x : K} {a b : ℕ} (h : a ≤ b)
    (hx : AlgOfSize a y x) : AlgOfSize b y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, (boundedDegree_2 _ (Option τ) a b H H).1 h hb, he⟩

theorem leSelfPow_3 {G : ℕ → ℕ} (hG : ValuationCondition G) (hA : ArithmeticAbelianHeightsCondition_8 G) {s : ℕ} {T : ConeConeFrameData g M} (hL : ArithmeticAbelianHeightsCondition_13 g M)
    (hs : LevelCardFrameConeData T s) {N : ℕ} (inlInr : 0 < N) (hN : (G^[10] s)! ∣ N) (k : Fin T.r) :
    SmoothChartCondition_2 (T.ConeCarrier N k) (algebraMapSubalgebraOpens (g := g) M) := by
  classical
  obtain ⟨-, hM, h4, -, ht, -⟩ := hL
  have h2 : 2 ∣ M := (by norm_num : (2 : ℕ) ∣ 4).trans h4
  obtain ⟨⟨logHeightInProof_12, -⟩, -, hRingsIdentity⟩ := hA
  have toSInProof : SizeCalculus.AlgOfSizeQuotOfSizeCondition G := logHeightInProof_12.2.1
  have hSA : FamFormallySmoothCondition G := hRingsIdentity.2.2.2.1
  have hMvPolynomialEqZero : ∀ b, b + 2 ≤ G b := fun b => (Nat.le_self_pow (by omega) (b + 2)).trans (hG.2 b)
  have hidImpl : id ≤ G := fun b => (Nat.le_add_right b 2).trans (hMvPolynomialEqZero b)
  have hitImpl : Monotone fun n => G^[n] s := fun i j hij => Function.monotone_iterate_of_id_le hidImpl hij s
  have hs1 : 1 ≤ s := by have := hs.level; omega
  have hPowEqLeTrans_13 : G s ≤ G^[10] s := hitImpl (by norm_num : 1 ≤ 10)
  have hG2Impl : G (G s) ≤ G^[10] s := hitImpl (by norm_num : 2 ≤ 10)
  have hfac : (s + 2)! ∣ N := (Nat.factorial_dvd_factorial ((hMvPolynomialEqZero s).trans hPowEqLeTrans_13)).trans hN
  have coreInProof_93 : 2 * T.N₀ ∣ N := by
    have h1 : s ! * 2 ∣ (s + 2)! := Nat.factorial_mul_factorial_dvd_factorial_add s 2
    have h3 : T.N₀ * 2 ∣ s ! * 2 := mul_dvd_mul_right hs.addLtCard.2.2.2.2 2
    rw [mul_comm]
    exact h3.trans (h1.trans hfac)
  have hRangeEqFactorial : (G (G s))! ∣ N := (Nat.factorial_dvd_factorial hG2Impl).trans hN
  obtain ⟨τ, _, y, hy, hfam⟩ := hs.sized
  let E : FieldCharZeroCharZeroQuotData := FieldCharZeroCharZeroQuotData.mk (SubalgebraOpensCarrier g) τ y hy
  have hFamIdentity_16 : E.FamImpl s (encodeBound T) := hfam
  have hN' : (N : SubalgebraOpensCarrier g) ≠ 0 := Nat.cast_ne_zero.2 inlInr.ne'
  have hValueEqZero_20 : fractionRingSubalgebraOpens g (T.ρ (T.ch k)) ≠ 0 := T.algebraMapNeZero_11 k
  have hEvalSubringEqZero : algebraMap T.cone.subalgebraInProof_17 (SubalgebraOpensCarrier g) (T.cone.zMod_22 (T.ch k)) = fractionRingSubalgebraOpens g (T.ρ (T.ch k)) :=
    rfl
  have hComapAlgebraMap := aevalIdentity_571 T
  have hx : ∀ l, AlgOfSize s E.y (fractionRingSubalgebraOpens g (T.ρ (X l))) := fun l => hFamIdentity_16.2.2 (.inl l)
  have hB1 : Bounded s (1 : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ) := by
    simpa using (boundedDegree_2 _ (T.cone.θ ⊕ T.cone.η) s s 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
  have hBX : ∀ (σ : Type) (i : σ), Bounded s (X i : MvPolynomial σ ℤ) := fun σ i =>
    (boundedDegree_2 σ σ 1 s (X i) 0).1 hs1 ((boundedDegree_2 σ σ 1 s 0 0).2.2.1 i)
  let w : Option (T.cone.θ ⊕ T.cone.η) → SubalgebraOpensCarrier g :=
    fun o => o.elim (fractionRingSubalgebraOpens g (T.ρ (T.ch k)))⁻¹ fun l => fractionRingSubalgebraOpens g (T.ρ (X l))
  have hAlgOfSizeEqHsize : ∀ o, AlgOfSize (G s) E.y (w o) := by
    rintro (_ | l)
    · refine (toSInProof E s (T.cone.θ ⊕ T.cone.η)).1 _ _ hx ⟨1, T.ch k, hB1, hs.formsImpl.2.2.1 k, ?_, ?_⟩
      · rw [← hComapAlgebraMap]; exact hValueEqZero_20
      · rw [← hComapAlgebraMap, map_one]; exact mul_inv_cancel₀ hValueEqZero_20
    · exact algOfSize (hidImpl s) (hx l)
  have withZeroInProof : E.FamImpl (G s) w := by
    refine ⟨hFamIdentity_16.1.trans (hidImpl s), ?_, hAlgOfSizeEqHsize⟩
    have hc := hFamIdentity_16.2.1
    have := hMvPolynomialEqZero s
    simp only [Fintype.card_option, Fintype.card_sum] at hc ⊢
    omega
  have hI : ∀ t : SubalgebraOpensCarrier g, t ∈ localizationAwayMap (SubalgebraOpensCarrier g) (T.polynomialMvPolynomial_5 N k) ↔ t ∈ subringInProof_59 N w := by
    intro t
    constructor
    · intro ht
      induction ht using Algebra.adjoin_induction with
      | mem u hu =>
        rw [Set.mem_singleton_iff] at hu
        subst hu
        rw [T.algebraMapIdentity_110, mul_inv]
        exact mul_mem (Subring.subset_closure (Set.mem_insert _ _))
          (Subring.subset_closure (Set.mem_insert_of_mem _ ⟨none, rfl⟩))
      | algebraMap r =>
        obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective r
        change fractionRingSubalgebraOpens g (T.ρ F) ∈ _
        rw [hComapAlgebraMap]
        refine Subring.closure_mono ?_ (aevalMemSubring _ F)
        rintro u ⟨l, rfl⟩
        exact Set.mem_insert_of_mem _ ⟨some l, rfl⟩
      | add u v _ _ hu hvImpl => exact add_mem hu hvImpl
      | mul u v _ _ hu hvImpl => exact mul_mem hu hvImpl
    · intro ht
      refine (Subring.closure_le (t := (localizationAwayMap (SubalgebraOpensCarrier g) (T.polynomialMvPolynomial_5 N k)).toSubring)).2 ?_ ht
      rintro u (rfl | ⟨o, rfl⟩)
      · have e : (N : SubalgebraOpensCarrier g)⁻¹ = algebraMap T.cone.subalgebraInProof_17 (SubalgebraOpensCarrier g) (T.cone.zMod_22 (T.ch k)) *
            (algebraMap T.cone.subalgebraInProof_17 (SubalgebraOpensCarrier g) (T.polynomialMvPolynomial_5 N k))⁻¹ := by
          rw [T.algebraMapIdentity_110, hEvalSubringEqZero]
          field_simp
        change (N : SubalgebraOpensCarrier g)⁻¹ ∈ localizationAwayMap (SubalgebraOpensCarrier g) (T.polynomialMvPolynomial_5 N k)
        rw [e]
        exact mul_mem (Subalgebra.algebraMap_mem _ _) (Algebra.subset_adjoin rfl)
      · rcases o with _ | l
        · have e : (fractionRingSubalgebraOpens g (T.ρ (T.ch k)))⁻¹ = (N : SubalgebraOpensCarrier g) *
              (algebraMap T.cone.subalgebraInProof_17 (SubalgebraOpensCarrier g) (T.polynomialMvPolynomial_5 N k))⁻¹ := by
            rw [T.algebraMapIdentity_110, hEvalSubringEqZero]
            field_simp
          change (fractionRingSubalgebraOpens g (T.ρ (T.ch k)))⁻¹ ∈ localizationAwayMap (SubalgebraOpensCarrier g) (T.polynomialMvPolynomial_5 N k)
          rw [e]
          exact mul_mem (natCast_mem _ N) (Algebra.subset_adjoin rfl)
        · exact Subalgebra.algebraMap_mem _ (T.cone.zMod_22 (X l))
  have hsub : ∀ t, t ∈ subringInProof_59 N w → t ∈ subalgebraInProof_16 w := fun t ht => by
    refine (Subring.closure_le (t := (subalgebraInProof_16 w).toSubring)).2 ?_ ht
    rintro u (rfl | ⟨o, rfl⟩)
    · have e : (N : SubalgebraOpensCarrier g)⁻¹ = algebraMap ℚ (SubalgebraOpensCarrier g) (N : ℚ)⁻¹ := by simp
      change (N : SubalgebraOpensCarrier g)⁻¹ ∈ subalgebraInProof_16 w
      rw [e]
      exact Subalgebra.algebraMap_mem _ _
    · exact Algebra.subset_adjoin ⟨o, rfl⟩
  have hIooIdentity : ∀ t : SubalgebraOpensCarrier g, t ∈ subalgebraInProof_31 (T.ConeCarrier N k) (SubalgebraOpensCarrier g) ↔ t ∈ subalgebraInProof_16 w := by
    intro t
    constructor
    · intro ht
      obtain ⟨n, b, hn, hb⟩ := (subalgebraIffAlgebraMap _ _).1 ht
      have hb' : (b : SubalgebraOpensCarrier g) ∈ subalgebraInProof_16 w := hsub _ ((hI _).1 b.2)
      have hn' : (n : SubalgebraOpensCarrier g) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
      have e : t = algebraMap ℚ (SubalgebraOpensCarrier g) (n : ℚ)⁻¹ * (b : SubalgebraOpensCarrier g) := by
        rw [map_inv₀, map_natCast]
        change t = (n : SubalgebraOpensCarrier g)⁻¹ * algebraMap (T.ConeCarrier N k) (SubalgebraOpensCarrier g) b
        rw [← hb]
        field_simp
      rw [e]
      exact mul_mem (Subalgebra.algebraMap_mem _ _) hb'
    · intro ht
      induction ht using Algebra.adjoin_induction with
      | mem u hu =>
        obtain ⟨o, rfl⟩ := hu
        exact Subalgebra.algebraMap_mem (subalgebraInProof_31 (T.ConeCarrier N k) (SubalgebraOpensCarrier g))
          (⟨w o, (hI _).2 (Subring.subset_closure (Set.mem_insert_of_mem _ ⟨o, rfl⟩))⟩ : T.ConeCarrier N k)
      | algebraMap q =>
        refine (subalgebraIffAlgebraMap _ _).2 ⟨q.den, (q.num : T.ConeCarrier N k), q.den_pos, ?_⟩
        rw [map_intCast, eq_ratCast, Rat.cast_def]
        have hd : (q.den : SubalgebraOpensCarrier g) ≠ 0 := Nat.cast_ne_zero.2 q.den_pos.ne'
        field_simp
      | add u v _ _ hu hvImpl => exact add_mem hu hvImpl
      | mul u v _ _ hu hvImpl => exact mul_mem hu hvImpl
  obtain ⟨IsAlgClosedRangeCondition⟩ := T.injectiveSubtype inlInr coreInProof_93 k
  obtain ⟨P, hP, -⟩ := IsAlgClosedRangeCondition.derivEqVolume hM h2
  intro c
  have hc0 : algebraMapSubalgebraOpens (g := g) M c ≠ 0 := valueNeZero_47 M c
  let z : CharZeroDerivationRankGermData g M → SubalgebraOpensCarrier g := fun a => algebraMapSubalgebraOpens (g := g) M a / algebraMapSubalgebraOpens M c
  have iooCarrier_4 : E.FamImpl (G s) z := by
    refine ⟨hFamIdentity_16.1.trans (hidImpl s), ?_, fun a => ?_⟩
    · have hc := hFamIdentity_16.2.1
      have := hMvPolynomialEqZero s
      simp only [Fintype.card_sum] at hc
      omega
    · refine (toSInProof E s (CharZeroDerivationRankGermData g M)).1 (algebraMapSubalgebraOpens M) _ (fun a => hFamIdentity_16.2.2 (.inr a))
        ⟨X a, X c, hBX _ a, hBX _ c, ?_, ?_⟩
      · rw [aeval_X]; exact hc0
      · rw [aeval_X, aeval_X]
        change algebraMapSubalgebraOpens M c * (algebraMapSubalgebraOpens M a / algebraMapSubalgebraOpens M c) = _
        field_simp
  have hQ := (T.injectiveSubtypeSubalgebraOpens hM h2 ht inlInr coreInProof_93 k P hP).1 c
  have hQ' : Algebra.Smooth (subalgebraInProof_16 w) (Algebra.adjoin (subalgebraInProof_16 w) (Set.range z)) :=
    smoothAdjoin_3 Subtype.val_injective Subtype.val_injective
      (fun u => ⟨fun ⟨a, ha⟩ => ⟨⟨u, (hIooIdentity u).1 (ha ▸ a.2)⟩, rfl⟩,
        fun ⟨a, ha⟩ => ⟨⟨u, (hIooIdentity u).2 (ha ▸ a.2)⟩, rfl⟩⟩) (Set.range z) hQ
  have hZImpl := hSA E (G s) _ _ w z withZeroInProof iooCarrier_4 hQ'.formallySmooth N inlInr.ne' hRangeEqFactorial
  exact smoothAdjoin_3 Subtype.val_injective Subtype.val_injective
    (fun u => ⟨fun ⟨a, ha⟩ => ⟨⟨u, (hI u).2 (ha ▸ a.2)⟩, rfl⟩,
      fun ⟨a, ha⟩ => ⟨⟨u, (hI u).1 (ha ▸ a.2)⟩, rfl⟩⟩) (Set.range z) hZImpl

end Arithmetic.AbelianHeights.SizedThetaPresentations
