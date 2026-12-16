import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply
import P.EffectiveFunctionFields.DivisorialForms.BoundedDegree
import P.EffectiveFunctionFields.DivisorialForms.DegreeOfLeE
import P.EffectiveFunctionFields.DivisorialForms.TraceMemAdjoin
import P.EffectiveFunctionFields.DivisorialForms.IntermediateFieldIdentity
import P.EffectiveFunctionFields.DivisorialForms.CutOutInWeight

noncomputable section

namespace Arithmetic.MilnorWood.TupleHeightInequality

open MvPolynomial Module Arithmetic.V Arithmetic.V.EffectiveForm
open MvPolynomial Module Arithmetic.V Arithmetic.V.EffectiveForm

namespace genBasis

variable {K : Type} [Field K] [CharZero K]

theorem algOfSize {g g' : ℕ} {σ : Type} {τ : σ → K} {x : K} (h : g ≤ g')
    (hx : AlgOfSize g τ x) : AlgOfSize g' τ x := by
  obtain ⟨H, hH, hb, h0⟩ := hx
  exact ⟨H, hH, ((boundedDegree_2 _ σ g g' H H).1 h hb), h0⟩

theorem algOfSize_12 {K' : Type} [Field K'] (f : K →+* K') {g : ℕ} {σ : Type} {τ : σ → K}
    {x : K} (hx : AlgOfSize g (f ∘ τ) (f x)) : AlgOfSize g τ x := by
  obtain ⟨H, hH, hb, h0⟩ := hx
  refine ⟨H, hH, hb, ?_⟩
  have : f (aeval (fun o : Option σ => o.elim x τ) H) = aeval (fun o : Option σ =>
      o.elim (f x) (f ∘ τ)) H := by
    rw [show (fun o : Option σ => o.elim (f x) (f ∘ τ)) = f.toIntAlgHom ∘ (fun o : Option σ =>
        o.elim x τ) by
      funext o; cases o <;> rfl]
    change f.toIntAlgHom _ = _
    rw [MvPolynomial.comp_aeval_apply]
    rfl
  rw [h0] at this
  exact f.injective (by rw [this, map_zero])


theorem boundedDegree_10 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded g P) :
    Bounded g' P :=
  (boundedDegree_2 σ σ g g' P P).1 h hP

theorem mvPolynomialBound_3 {σ : Type} (i : σ) : Bounded 1 (X i : MvPolynomial σ ℤ) :=
    (boundedDegree_2 σ σ 0 0 0 0).2.2.1 i

theorem boundedDegreeMvPolynomial_6 {σ : Type} {g : ℕ} (m : ℤ) (hm : m.natAbs ≤ 2 ^ g) : Bounded g (C m : MvPolynomial σ ℤ)
    :=
  (boundedDegree_2 σ σ g g 0 0).2.2.2.1 m hm

theorem boundedDegree_86 {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded g P) : Bounded g (-P) :=
  (boundedDegree_2 σ σ g g P P).2.2.2.2.1 hP

theorem boundedDegree_39 {σ : Type} {g : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded g P) (hQ : Bounded g Q) :
    Bounded (g + 1) (P + Q) :=
  (boundedDegree_2 σ σ g g P Q).2.2.2.2.2.1 hP hQ

theorem boundedDegree_11 {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded g P) (hQ : Bounded g' Q) :
    Bounded (g + g') (P * Q) :=
  (boundedDegree_2 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

theorem boundedDegree_72 {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded g P) (k : ℕ) : Bounded (k *
    g) (P ^ k) :=
  (boundedDegree_2 σ σ g g P P).2.2.2.2.2.2.2.1 hP k

theorem boundedDegreeMembership_11 {σ ι : Type} {g : ℕ} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) (hf : ∀ i ∈ s,
    Bounded g (f i)) :
    Bounded (g + s.card) (∑ i ∈ s, f i) ∧ Bounded (s.card * g) (∏ i ∈ s, f i) :=
  (boundedDegree_2 σ ι g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f hf

theorem aevalMembership_6 {n : ℕ} (τ : Fin n → K) (P : MvPolynomial (Fin n) ℤ) : aeval τ P ∈ ring τ :=
    by
  show _ ∈ Algebra.adjoin ℚ (Set.range τ)
  rw [← MvPolynomial.aeval_map_algebraMap ℚ, Algebra.adjoin_range_eq_range_aeval]
  exact ⟨_, rfl⟩

theorem mvPolynomialDvdC {σ κ : Type} [Field κ] [CharZero κ] (l : σ) (c : MvPolynomial σ ℤ)
    (h : (X l : MvPolynomial σ κ) ∣ MvPolynomial.map (algebraMap ℤ κ) c) : (X l : MvPolynomial σ
        ℤ) ∣ c := by
  classical
  rw [MvPolynomial.X_dvd_iff_modMonomial_eq_zero] at h ⊢
  ext m
  have := congrArg (fun p : MvPolynomial σ κ => p.coeff m) h
  by_cases hm : Finsupp.single l 1 ≤ m
  · rw [MvPolynomial.coeff_modMonomial_of_le _ hm]; rfl
  · rw [MvPolynomial.coeff_modMonomial_of_not_le _ hm, MvPolynomial.coeff_map] at this
    rw [MvPolynomial.coeff_modMonomial_of_not_le _ hm]
    have h0 : (algebraMap ℤ κ) (c.coeff m) = 0 := by simpa using this
    have : c.coeff m = 0 := by simpa using h0
    simpa using this

theorem intermediateFieldInProof_76 {ι : Type} [Finite ι] (y : ι → K) (hy : gen y = ⊤) :
    (⊤ : IntermediateField (⊥ : IntermediateField ℚ K) K).FG := by
  refine IntermediateField.fg_def.2 ⟨Set.range y, Set.finite_range y, ?_⟩
  apply IntermediateField.restrictScalars_injective ℚ
  rw [IntermediateField.restrictScalars_adjoin_eq_sup, bot_sup_eq,
      IntermediateField.restrictScalars_top]
  exact hy

theorem adjoinIdentity_26 (s : Set K) :
    (Algebra.adjoin (⊥ : IntermediateField ℚ K) s).restrictScalars ℚ = Algebra.adjoin ℚ s := by
  rw [Algebra.Subalgebra.restrictScalars_adjoin]
  refine sup_eq_right.mpr ?_
  rintro _ ⟨c, rfl⟩
  obtain ⟨r, hr⟩ := IntermediateField.mem_bot.mp c.2
  show (c : K) ∈ _
  rw [← hr]; exact Subalgebra.algebraMap_mem _ r

theorem isTranscendenceBasisIntermediate_4 {n : ℕ} {τ : Fin n → K} (hτ : IsTranscendenceBasis ℚ τ) (l : Fin n) :
    IsTranscendenceBasis (⊥ : IntermediateField ℚ K) (Function.update τ l (τ l)⁻¹) := by
  have hind := Arithmetic.CompleteVarieties.AlgebraicIndependentMvPolynomial.algebraicIndependentUpdate hτ.1 l
  have : Algebra.IsAlgebraic ℚ (⊥ : IntermediateField ℚ K) := Algebra.IsAlgebraic.of_finite _ _
  have linearIndependentInProof_55 : AlgebraicIndependent (⊥ : IntermediateField ℚ K) (Function.update τ l (τ l)⁻¹) :=
    hind.extendScalars _
  refine (linearIndependentInProof_55.isTranscendenceBasis_iff_isAlgebraic).2 ⟨fun z => ?_⟩
  have h1 : IsAlgebraic (Algebra.adjoin ℚ (Set.range τ)) z := hτ.isAlgebraic.isAlgebraic z
  rw [← IntermediateField.isAlgebraic_adjoin_iff,
    ← Arithmetic.CompleteVarieties.AlgebraicIndependentMvPolynomial.intermediateFieldIdentity_18 τ l,
        IntermediateField.isAlgebraic_adjoin_iff,
    ← adjoinIdentity_26] at h1
  exact h1

theorem minpolyDistinct {n : ℕ} {τ : Fin n → K} {θ : K} {W : Polynomial (MvPolynomial (Fin n) ℤ)}
    (hW : MonicSubalgebraMetricCondition τ θ W) :
    0 < (minpoly (IntermediateField.adjoin ℚ (Set.range τ)) θ).natDegree ∧
    (minpoly (IntermediateField.adjoin ℚ (Set.range τ)) θ).natDegree ≤ W.natDegree ∧
    Polynomial.aeval θ (Polynomial.derivative (minpoly (IntermediateField.adjoin ℚ (Set.range τ))
        θ)) ≠ 0 ∧
    ∀ x, x = ∑ i : Fin (minpoly (IntermediateField.adjoin ℚ (Set.range τ)) θ).natDegree,
      ((Algebra.trace (IntermediateField.adjoin ℚ (Set.range τ)) K (x * θ ^ (i : ℕ)) :
        IntermediateField.adjoin ℚ (Set.range τ)) : K) *
      ((minpolyDiv (IntermediateField.adjoin ℚ (Set.range τ)) θ).coeff i /
        Polynomial.aeval θ (Polynomial.derivative (minpoly (IntermediateField.adjoin ℚ (Set.range
            τ)) θ))) := by
  classical
  set L := IntermediateField.adjoin ℚ (Set.range τ) with hLdef
  have hIntermediateFieldIdentity_4 : ∀ i, τ i ∈ L := fun i => IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self i)
  let φ : MvPolynomial (Fin n) ℤ →+* L := (MvPolynomial.aeval (fun i => (⟨τ i,
      hIntermediateFieldIdentity_4 i⟩ : L))).toRingHom
  have hφ : (algebraMap L K).comp φ = (aeval τ).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [φ]
    · intro i; simp [φ]
  have withTopInProof_6 : Polynomial.aeval θ (W.map φ) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hφ]; exact hW.2.1
  have hmonImpl : (W.map φ).Monic := hW.1.map φ
  have hIsIntegralIdentity_4 : IsIntegral L θ := ⟨W.map φ, hmonImpl, withTopInProof_6⟩
  have hdegImpl : (minpoly L θ).natDegree ≤ W.natDegree := by
    have := Polynomial.natDegree_le_of_dvd (minpoly.dvd L θ withTopInProof_6) hmonImpl.ne_zero
    rwa [hW.1.natDegree_map] at this
  have htop : IntermediateField.adjoin L {θ} = ⊤ := by
    apply IntermediateField.restrictScalars_injective ℚ
    rw [IntermediateField.restrictScalars_adjoin_eq_sup, IntermediateField.restrictScalars_top,
        eq_top_iff,
      ← hW.2.2.2, IntermediateField.adjoin_le_iff]
    rintro _ ⟨o, rfl⟩
    rcases o with _ | j
    · show θ ∈ L ⊔ IntermediateField.adjoin ℚ {θ}
      exact (le_sup_right : IntermediateField.adjoin ℚ {θ} ≤ L ⊔ _)
          (IntermediateField.mem_adjoin_simple_self ℚ θ)
    · show τ j ∈ L ⊔ IntermediateField.adjoin ℚ {θ}
      exact (le_sup_left : L ≤ L ⊔ _) (hIntermediateFieldIdentity_4 j)
  have hadj : Algebra.adjoin L {θ} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hIsIntegralIdentity_4.isAlgebraic, htop,
      IntermediateField.top_toSubalgebra]
  let pb := PowerBasis.ofAdjoinEqTop hIsIntegralIdentity_4 hadj
  have hgen : pb.gen = θ := PowerBasis.ofAdjoinEqTop_gen hIsIntegralIdentity_4 hadj
  have hdim : pb.dim = (minpoly L θ).natDegree := PowerBasis.ofAdjoinEqTop_dim hIsIntegralIdentity_4 hadj
  have : FiniteDimensional L K := pb.finite
  have : Algebra.IsSeparable L K := Algebra.IsAlgebraic.isSeparable_of_perfectField
  refine ⟨minpoly.natDegree_pos hIsIntegralIdentity_4, hdegImpl,
    (Algebra.IsSeparable.isSeparable L θ).aeval_derivative_ne_zero (minpoly.aeval L θ), fun x => ?_⟩
  conv_lhs => rw [← pb.basis.traceDual.sum_repr x]
  refine Fintype.sum_equiv (finCongr hdim) _ _ fun i => ?_
  rw [Module.Basis.traceDual_repr_apply, Module.Basis.traceDual_powerBasis_eq,
      Algebra.traceForm_apply,
    PowerBasis.coe_basis, hgen, Algebra.smul_def, IntermediateField.algebraMap_apply]
  simp

theorem algebraMapEqAeval_27 {n : ℕ} (τ : Fin n → K) : ∃ φ : MvPolynomial (Fin n) ℤ →+*
    IntermediateField.adjoin ℚ (Set.range τ),
    (algebraMap (IntermediateField.adjoin ℚ (Set.range τ)) K).comp φ = (aeval τ).toRingHom := by
  have hIntermediateFieldIdentity_4 : ∀ i, τ i ∈ IntermediateField.adjoin ℚ (Set.range τ) :=
    fun i => IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self i)
  refine ⟨(MvPolynomial.aeval (fun i => (⟨τ i,
      hIntermediateFieldIdentity_4 i⟩ : IntermediateField.adjoin ℚ (Set.range τ)))).toRingHom, ?_⟩
  apply MvPolynomial.ringHom_ext
  · intro r; simp
  · intro i; simp

theorem aevalEqPolynomial_6 {σ A : Type} [CommRing A] (v : Option σ → A) (R : MvPolynomial (Option σ) ℤ) :
    aeval v R = Polynomial.eval₂ (aeval (v ∘ some)).toRingHom (v none) (optionEquivLeft ℤ σ R) := by
  have h : (aeval v).toRingHom =
      (Polynomial.eval₂RingHom (aeval (v ∘ some)).toRingHom (v none)).comp
      (optionEquivLeft ℤ σ).toRingEquiv.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp
    · rintro (_ | s) <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]
  exact congrArg (fun f => f R) h

theorem algOfSize_2 {σ : Type} {τ : σ → K} {b : ℕ} (hb : 1 ≤ b) : AlgOfSize b τ 0 :=
  ⟨X none, X_ne_zero _, boundedDegree_10 hb (mvPolynomialBound_3 _), by simp⟩

theorem boundedDegreeMvPolynomial_16 (N k : ℕ) : Bounded (N + 2 ^ N) (MvPolynomial.esymm (Fin N) ℤ k) := by
  classical
  rw [MvPolynomial.esymm]
  have h := (boundedDegreeMembership_11 (g := N) (Finset.powersetCard k (Finset.univ : Finset (Fin N)))
    (fun t => ∏ i ∈ t, (X i : MvPolynomial (Fin N) ℤ)) fun t ht => by
      have := (boundedDegreeMembership_11 (g := 1) t (fun i => (X i : MvPolynomial (Fin N) ℤ)) fun i _ => mvPolynomialBound_3 i).2
      refine boundedDegree_10 ?_ this
      have := Finset.card_le_univ t
      simp only [Fintype.card_fin] at this
      omega).1
  refine boundedDegree_10 ?_ h
  have : (Finset.powersetCard k (Finset.univ : Finset (Fin N))).card ≤ 2 ^ N := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact Nat.choose_le_two_pow N k
  omega

theorem algOfSizeMinpoly {G : ℕ → ℕ} (logHeightInProof_12 : SizeCalculus.ModelCondition G) (hG : ValuationCondition G) {g n : ℕ} {τ : Fin n → K}
    (hτ : AlgebraicIndependent ℚ τ) {θ : K} {W : Polynomial (MvPolynomial (Fin n) ℤ)}
    (hW : MonicSubalgebraMetricCondition τ θ W) (hsizeInProof_2 : NatDegreeBoundedDegreeCondition (G g) W) (j : ℕ) :
    AlgOfSize (G^[4] g) τ ((minpoly (IntermediateField.adjoin ℚ (Set.range τ)) θ).coeff j : K) := by
  classical
  obtain ⟨hpos, hdegImpl, -, -⟩ := minpolyDistinct hW
  obtain ⟨φ, hφ⟩ := algebraMapEqAeval_27 τ
  have hN : (minpoly (IntermediateField.adjoin ℚ (Set.range τ)) θ).natDegree ≤ G g :=
      hdegImpl.trans hsizeInProof_2.1
  have h1 : 1 ≤ G^[4] g := by have := hG.addLeMax 4 g; omega
  by_cases hj : (minpoly (IntermediateField.adjoin ℚ (Set.range τ)) θ).natDegree < j
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hj]; simpa using algOfSize_2 (τ := τ) h1
  rw [not_lt] at hj
  have hintInProof : IsIntegral (IntermediateField.adjoin ℚ (Set.range τ)) θ := by
    by_contra h; rw [minpoly.eq_zero h] at hpos; simp at hpos
  have hMonicEqMonicProdOfMonic := minpoly.monic hintInProof
  set P := minpoly (IntermediateField.adjoin ℚ (Set.range τ)) θ with hPdef
  set N := P.natDegree with hXIdentity_2
  let ι : K →+* AlgebraicClosure K := algebraMap K (AlgebraicClosure K)
  let f : IntermediateField.adjoin ℚ (Set.range τ) →+* AlgebraicClosure K :=
    ι.comp (algebraMap (IntermediateField.adjoin ℚ (Set.range τ)) K)
  have hIsIntegralIdentity_4 : Polynomial.aeval θ (W.map φ) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hφ]; exact hW.2.1
  have hdvd : P.map f ∣ (W.map φ).map f := Polynomial.map_dvd f (minpoly.dvd _ θ hIsIntegralIdentity_4)
  have hNatDegreeEqPolynomial_3 : (P.map f).natDegree = N := Polynomial.natDegree_map f
  have hsplit : (P.map f).Splits := IsAlgClosed.splits _
  have hcard : (P.map f).roots.card = N :=
      by rw [← hNatDegreeEqPolynomial_3]; exact Polynomial.splits_iff_card_roots.mp hsplit
  have hcoeff : (P.map f).coeff j = (-1) ^ (N - j) * (P.map f).roots.esymm (N - j) := by
    rw [Polynomial.coeff_eq_esymm_roots_of_splits hsplit (by rw [hNatDegreeEqPolynomial_3]; exact hj), hNatDegreeEqPolynomial_3,
      (hMonicEqMonicProdOfMonic.map f).leadingCoeff, one_mul]
  let r : Fin (P.map f).roots.toList.length → AlgebraicClosure K := (P.map f).roots.toList.get
  have hr : Multiset.map r Finset.univ.val = (P.map f).roots := by
    rw [Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList]
  have hlen : (P.map f).roots.toList.length = N := by rw [Multiset.length_toList, hcard]
  have hcomp : f.comp φ = (aeval (ι ∘ τ)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [f]
    · intro i
      have := congrArg (fun h => ι (h (X i))) hφ
      simpa [f] using this
  have oneLeExpExp : ∀ i, W.eval₂ (aeval (ι ∘ τ)).toRingHom (r i) = 0 := fun i => by
    have hmem : r i ∈ (P.map f).roots := by rw [← Multiset.mem_toList]; exact List.get_mem _ _
    have h0 : Polynomial.eval (r i) (P.map f) = 0 :=
        (Polynomial.mem_roots (hMonicEqMonicProdOfMonic.map f).ne_zero).1 hmem
    have h2 := Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hdvd h0
    rwa [Polynomial.map_map, hcomp, Polynomial.eval_map] at h2
  have hb1 : 2 * G g + 1 ≤ G^[3] g := by
    have h2g : 2 ≤ G^[1] g := by
      have := hG.addBound_4 g; simp only [Function.iterate_one]; omega
    have h2 : 2 * G g ≤ G^[2] g := hG.mulLeMax (i := 1) h2g le_rfl
    exact hG.add_memInProof h2 (by have := hG.addLeMax 2 g; omega)
  have hrs : ∀ i, AlgOfSize (G^[3] g) (ι ∘ τ) (r i) := fun i => by
    refine ⟨(optionEquivLeft ℤ (Fin n)).symm W, ?_, ?_, ?_⟩
    · intro h; apply hW.1.ne_zero
      have := congrArg (optionEquivLeft ℤ (Fin n)) h
      simpa using this
    · refine boundedDegree_10 hb1 ((boundedDegree_2 (Fin n) (Fin n) (G g) (G g) 0
        0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _ ?_)
      rw [AlgEquiv.apply_symm_apply]; exact hsizeInProof_2
    · rw [aevalEqPolynomial_6, AlgEquiv.apply_symm_apply]
      exact oneLeExpExp i
  have hind : AlgebraicIndependent ℚ (ι ∘ τ) :=
    hτ.map' (f := IsScalarTower.toAlgHom ℚ K (AlgebraicClosure K)) (RingHom.injective _)
  let E' : FieldCharZeroCharZeroQuotData := { K := AlgebraicClosure K, τ := Fin n, y := ι ∘ τ, indep := hind }
  have hbe : (P.map f).roots.toList.length + 2 ^ (P.map f).roots.toList.length ≤ G^[3] g := by
    rw [hlen]
    have h2 : 2 ^ N ≤ G^[2] g := hG.powLeExp (i := 1) hN
    exact hG.add_memInProof (hG.up (i := 1) hN (by norm_num)) h2
  have hq := (logHeightInProof_12.2.1 E' (G^[3] g) (Fin (P.map f).roots.toList.length)).1 r (ι (P.coeff j : K))
      hrs
    ⟨C ((-1) ^ (N - j)) * MvPolynomial.esymm (Fin (P.map f).roots.toList.length) ℤ (N - j), 1, ?_,
        ?_,
      by simp, ?_⟩
  · rw [← Function.iterate_succ_apply' G 3 g] at hq
    exact algOfSize_12 ι hq
  · exact boundedDegree_10 (by omega) (boundedDegree_11 (boundedDegreeMvPolynomial_6 (g := 0) ((-1) ^ (N - j)) (by simp [Int.natAbs_pow]))
      (boundedDegreeMvPolynomial_16 _ (N - j)))
  · simpa using boundedDegreeMvPolynomial_6 (σ := Fin (P.map f).roots.toList.length) (g := G^[3] g) 1
      (by rw [Int.natAbs_one]; exact Nat.one_le_two_pow)
  · have : ι (P.coeff j : K) = (P.map f).coeff j := by rw [Polynomial.coeff_map]; rfl
    rw [map_one, one_mul, this, hcoeff, map_mul, MvPolynomial.aeval_esymm_eq_multiset_esymm, hr]
    simp

theorem minpolyDivEqRange {L : Type} [Field L] [Algebra L K] {θ : K} (hθ : IsIntegral L θ) (i :
    ℕ) :
    (minpolyDiv L θ).coeff i = ∑ m ∈ Finset.range ((minpoly L θ).natDegree - i),
      algebraMap L K ((minpoly L θ).coeff (i + 1 + m)) * θ ^ m := by
  suffices h : ∀ k i, (minpoly L θ).natDegree - i = k → (minpolyDiv L θ).coeff i =
      ∑ m ∈ Finset.range k,
      algebraMap L K ((minpoly L θ).coeff (i + 1 + m)) * θ ^ m from h _ i rfl
  intro k
  induction k with
  | zero =>
    intro i hi
    rw [Finset.sum_range_zero]
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    have := natDegree_minpolyDiv_lt (R := L) hθ
    omega
  | succ k ih =>
    intro i hi
    rw [coeff_minpolyDiv, ih (i + 1) (by omega), Finset.sum_range_succ', Finset.sum_mul]
    simp only [pow_zero, mul_one, add_zero]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [pow_succ, show i + 1 + (m + 1) = i + 1 + 1 + m by omega]
    ring

theorem polynomialEqRange_7 {L : Type} [Field L] [Algebra L K] {θ : K} (hpos : 0 < (minpoly L
    θ).natDegree) :
    Polynomial.aeval θ (Polynomial.derivative (minpoly L θ)) =
        ∑ j ∈ Finset.range (minpoly L θ).natDegree,
      ((j : K) + 1) * algebraMap L K ((minpoly L θ).coeff (j + 1)) * θ ^ j := by
  rw [Polynomial.aeval_eq_sum_range' (Polynomial.natDegree_derivative_lt (by omega))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.coeff_derivative, Algebra.smul_def, map_mul]
  simp only [map_add, map_natCast, map_one]
  ring

theorem genInProof {d g : ℕ} (X : LocMeasureCondition d) (hy : X.FamImpl g X.y) : IndexMatrixCondition g X.τ := by
  refine ⟨X.basis.1, ?_, d + 2, hy.1, X.y, hy.2, X.top⟩
  have hinj : Function.Injective X.T := fun a b h => X.basis.1.injective (by simp [h])
  have := Fintype.card_le_of_injective _ hinj
  simp only [Fintype.card_fin] at this
  exact this.trans hy.1

theorem xMemO_2 {n : ℕ} {z : Fin n →
    K} {O : ValuationSubring K} (hO : ArithmeticCondition_2 O z) {ρ : K}
    (hρ : IsIntegral (ring z) ρ) : ρ ∈ O := by
  let S : Subalgebra ℚ K := { O.toSubring with algebraMap_mem' := fun q => by simpa using hO.1 q }
  have hle : ring z ≤ S := Algebra.adjoin_le (by rintro _ ⟨j, rfl⟩; exact hO.2 j)
  let φ : ring z →+* O :=
    { toFun := fun a => ⟨a, hle a.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hi : IsIntegral O ρ := IsIntegral.map_of_comp_eq φ (RingHom.id K) (by ext; rfl) hρ
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  rw [← hy]
  exact y.2

theorem isIntegralInProof_43 {S : Subalgebra ℚ K} {p : Polynomial K} (hp : p.Monic) (hS : ∀ j,
    p.coeff j ∈ S)
    {t : K} (ht : p.eval t = 0) : IsIntegral S t := by
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic (f := algebraMap S K)
    ((Polynomial.lifts_iff_coeff_lifts p).2 fun j => ⟨⟨_, hS j⟩, rfl⟩) hp
  exact ⟨q, hqm, by rw [← Polynomial.eval_map, hq, ht]⟩

theorem aevalMemUpdate {n : ℕ} (τ : Fin n → K) (l : Fin n) (P : MvPolynomial (Fin n) ℤ) (e : ℕ)
    (h : P.degreeOf l ≤ e) (hτ : τ l ≠ 0) :
    aeval τ P * (τ l)⁻¹ ^ e ∈ ring (Function.update τ l (τ l)⁻¹) := by
  classical
  have hmem : ∀ j, j ≠ l → τ j ∈ ring (Function.update τ l (τ l)⁻¹) := fun j hj => by
    have := Algebra.subset_adjoin (R := ℚ) (s := Set.range (Function.update τ l (τ l)⁻¹)) ⟨j, rfl⟩
    rwa [Function.update_of_ne hj] at this
  have hinv : (τ l)⁻¹ ∈ ring (Function.update τ l (τ l)⁻¹) := by
    have := Algebra.subset_adjoin (R := ℚ) (s := Set.range (Function.update τ l (τ l)⁻¹)) ⟨l, rfl⟩
    rwa [Function.update_self] at this
  rw [P.as_sum, map_sum, Finset.sum_mul]
  refine Subalgebra.sum_mem _ fun a ha => ?_
  have halImpl : a l ≤ e := (monomial_le_degreeOf l ha).trans h
  rw [aeval_monomial, Finsupp.prod_pow, ← Finset.mul_prod_erase _ _ (Finset.mem_univ l)]
  have h1 : (τ l)⁻¹ ^ e = (τ l)⁻¹ ^ (e - a l) * (τ l)⁻¹ ^ a l := by rw [← pow_add,
      Nat.sub_add_cancel halImpl]
  have h2 : τ l ^ a l * (τ l)⁻¹ ^ a l = 1 := by rw [← mul_pow, mul_inv_cancel₀ hτ, one_pow]
  have key : algebraMap ℤ K (P.coeff a) * (τ l ^ a l * ∏ j ∈ Finset.univ.erase l, τ j ^ a j) *
      (τ l)⁻¹ ^ e
      = algebraMap ℤ K (P.coeff a) * (∏ j ∈ Finset.univ.erase l, τ j ^ a j) *
          (τ l)⁻¹ ^ (e - a l) := by
    rw [h1]
    linear_combination (algebraMap ℤ K (P.coeff a) * (∏ j ∈ Finset.univ.erase l, τ j ^ a j) *
      (τ l)⁻¹ ^ (e - a l)) * h2
  rw [key]
  refine Subalgebra.mul_mem _ (Subalgebra.mul_mem _ ?_ ?_) (Subalgebra.pow_mem _ hinv _)
  · rw [eq_intCast]; exact intCast_mem _ _
  · exact Subalgebra.prod_mem _ fun j hj =>
      Subalgebra.pow_mem _ (hmem j (Finset.ne_of_mem_erase hj)) _

theorem isIntegralInProof_131 {n : ℕ} {τ : Fin n →
    K} {θ : K} {W : Polynomial (MvPolynomial (Fin n) ℤ)}
    (hW : MonicSubalgebraMetricCondition τ θ W) : IsIntegral (ring τ) θ := by
  refine isIntegralInProof_43 (p := W.map (aeval τ).toRingHom) (hW.1.map _) (fun j => ?_) ?_
  · rw [Polynomial.coeff_map]; exact aevalMembership_6 τ _
  · rw [Polynomial.eval_map]; exact hW.2.1

theorem isIntegralUpdate_2 {n : ℕ} {τ : Fin n → K} {θ : K} {W : Polynomial (MvPolynomial (Fin n) ℤ)}
    (hW : MonicSubalgebraMetricCondition τ θ W) {D : ℕ} (hD : ∀ k,
        (W.coeff k).totalDegree ≤ D) (l : Fin n) (hτ : τ l ≠ 0) :
    IsIntegral (ring (Function.update τ l (τ l)⁻¹)) (θ * (τ l)⁻¹ ^ D) := by
  have hm := hW.1.map (aeval τ).toRingHom
  refine isIntegralInProof_43 (p := (W.map (aeval τ).toRingHom).scaleRoots ((τ l)⁻¹ ^ D))
    ((Polynomial.monic_scaleRoots_iff _).2 hm) (fun j => ?_) ?_
  · rw [Polynomial.coeff_scaleRoots, hW.1.natDegree_map, Polynomial.coeff_map, ← pow_mul]
    refine aevalMemUpdate τ l _ _ ?_ hτ
    by_cases hj : j < W.natDegree
    · exact (MvPolynomial.degreeOf_le_totalDegree _ _).trans ((hD j).trans
        (Nat.le_mul_of_pos_right _ (by omega)))
    · rcases (not_lt.mp hj).eq_or_lt with h | h
      · rw [← h, hW.1.coeff_natDegree]; simp
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt h]; simp
  · have h0 : Polynomial.eval₂ (RingHom.id K) θ (W.map (aeval τ).toRingHom) = 0 := by
      rw [← Polynomial.eval, Polynomial.eval_map]; exact hW.2.1
    have := Polynomial.scaleRoots_eval₂_eq_zero (RingHom.id K) (s := (τ l)⁻¹ ^ D) h0
    rw [Polynomial.eval, mul_comm]; exact this

theorem isIntegralUpdate (polynomialInProof_117 : DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_12) {d : ℕ} (X : LocMeasureCondition d) {x : X.K} (hx : IsIntegral
    (ring X.τ) x)
    (g : ℕ) (valuationWithZero_4 : ∀ l O, UpdateCondition_2 X.τ l O → x / X.τ l ^ g ∈ O) (l : Fin X.n) :
    IsIntegral (ring (Function.update X.τ l (X.τ l)⁻¹)) (x / X.τ l ^ g) := by
  classical
  set τ' := Function.update X.τ l (X.τ l)⁻¹ with hτ'
  have hind : AlgebraicIndependent ℚ τ' :=
    Arithmetic.CompleteVarieties.AlgebraicIndependentMvPolynomial.algebraicIndependentUpdate X.basis.1 l
  by_contra hni
  have hIsIntegralAdjoin : ¬ IsIntegral (Algebra.adjoin (⊥ : IntermediateField ℚ X.K) (Set.range τ')) (x / X.τ
      l ^ g) := by
    intro h; apply hni
    have : IsIntegral ((Algebra.adjoin (⊥ : IntermediateField ℚ X.K) (Set.range
        τ')).restrictScalars ℚ)
      (x / X.τ l ^ g) := h
    rwa [adjoinIdentity_26] at this
  have hfg := intermediateFieldInProof_76 X.y X.top
  have hbasis := isTranscendenceBasisIntermediate_4 X.basis l
  obtain ⟨q, v, R, B, e, hq, hvImpl, polynomialAeval_26, hR, hB, -, hBle, -⟩ := polynomialInProof_117 X.K ⊥ hfg X.n τ' hbasis _ hIsIntegralAdjoin
  have factorialInProof_189 : ∀ r ∈ R, v r ≤ 1 := fun r hr => hBle r ((hB r).2 (isIntegral_algebraMap (x := (⟨r,
      hr⟩ : R))))
  have hq1Impl : ¬ q ∣ 1 := fun h => hq.not_isUnit (isUnit_of_dvd_one h)
  have aevalEqEvalEval : ∀ p, v (MvPolynomial.aeval τ' p) ≤ 1 := fun p => factorialInProof_189 _ ((hR _).2 ⟨p, 1, hq1Impl,
      by simp⟩)
  have hunit : ∀ c, ¬ q ∣ c → v (MvPolynomial.aeval τ' c) = 1 := fun c hc => by
    have hc0 : MvPolynomial.aeval τ' c ≠ 0 := fun h0 => hc (by
      rw [hbasis.1 (h0.trans (map_zero _).symm)]; exact dvd_zero q)
    have h1 := aevalEqEvalEval c
    have h2 : v (MvPolynomial.aeval τ' c)⁻¹ ≤ 1 :=
      factorialInProof_189 _ ((hR _).2 ⟨1, c, hc, by rw [map_one, inv_mul_cancel₀ hc0]⟩)
    rw [map_inv₀] at h2
    exact le_antisymm h1 ((inv_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff v).2 hc0))).1 h2)
  have hequiv := Valuation.isEquiv_valuation_valuationSubring v
  have hC : ∀ r : ℚ, (r : X.K) ∈ v.valuationSubring := fun r => by
    have := aevalEqEvalEval (MvPolynomial.C (algebraMap ℚ (⊥ : IntermediateField ℚ X.K) r))
    rw [MvPolynomial.aeval_C, ← IsScalarTower.algebraMap_apply, eq_ratCast] at this
    exact (v.mem_valuationSubring_iff _).2 this
  have hValuationSubringIdentity_9 : ∀ j, τ' j ∈ v.valuationSubring := fun j => by
    have := aevalEqEvalEval (MvPolynomial.X j)
    rw [MvPolynomial.aeval_X] at this
    exact (v.mem_valuationSubring_iff _).2 this
  have hρ : x / X.τ l ^ g ∈ v.valuationSubring := by
    by_cases algebraMapInProof_162 : q ∣ MvPolynomial.X l
    · refine valuationWithZero_4 l _ fun h => ⟨⟨hC, hValuationSubringIdentity_9⟩, ?_, fun c _ hc => ?_⟩
      · obtain ⟨r, hr⟩ := algebraMapInProof_162
        have h1 : v (τ' l) ≤ v (MvPolynomial.aeval τ' q) := by
          have : τ' l = MvPolynomial.aeval τ' q * MvPolynomial.aeval τ' r := by
            rw [← map_mul, ← hr, MvPolynomial.aeval_X]
          rw [this, map_mul]; exact mul_le_of_le_one_right' (aevalEqEvalEval r)
        exact hequiv.lt_one_iff_lt_one.1 (h1.trans_lt polynomialAeval_26)
      · obtain ⟨u, hu, hLogBound_46⟩ := MvPolynomial.dvd_X_iff_exists.1 algebraMapInProof_162
        have hqX : q = u • MvPolynomial.X l := by
          rcases hLogBound_46 with h | h
          · exact absurd (h ▸ hu.map MvPolynomial.C) hq.not_isUnit
          · exact h
        have hMvPolynomialIdentity_19 : (MvPolynomial.X l : MvPolynomial (Fin X.n) (⊥ : IntermediateField ℚ X.K)) ∣ q :=
          ⟨MvPolynomial.C u, by rw [hqX, MvPolynomial.smul_eq_C_mul, mul_comm]⟩
        have hnd : ¬ q ∣ MvPolynomial.map (algebraMap ℤ (⊥ : IntermediateField ℚ X.K)) c :=
          fun hd => hc (mvPolynomialDvdC l c (dvd_trans hMvPolynomialIdentity_19 hd))
        have := hunit _ hnd
        rw [MvPolynomial.aeval_map_algebraMap] at this
        exact hequiv.eq_one_iff_eq_one.1 this
    · have hl : v (τ' l) = 1 := by
        have := hunit (MvPolynomial.X l) algebraMapInProof_162
        rwa [MvPolynomial.aeval_X] at this
      have inlInProof_60 : v (X.τ l) = 1 := by
        have : τ' l = (X.τ l)⁻¹ := Function.update_self _ _ _
        rw [this, map_inv₀] at hl; exact inv_eq_one.1 hl
      have hxO : x ∈ v.valuationSubring := by
        refine xMemO_2 (z := X.τ) ⟨hC, fun j => ?_⟩ hx
        by_cases hj : j = l
        · subst hj; exact (v.mem_valuationSubring_iff _).2 inlInProof_60.le
        · have : τ' j = X.τ j := Function.update_of_ne hj _ _
          rw [← this]; exact hValuationSubringIdentity_9 j
      rw [Valuation.mem_valuationSubring_iff] at hxO ⊢
      rw [map_div₀, map_pow, inlInProof_60, one_pow, div_one]; exact hxO
  rw [Valuation.mem_valuationSubring_iff] at hρ
  exact absurd hvImpl (not_lt.mpr hρ)

theorem aevalEqTrace {n : ℕ} {τ : Fin n → K} (hτ : AlgebraicIndependent ℚ τ) {x θ : K}
    (hx : IsIntegral (ring τ) x) (hθ : IsIntegral (ring τ) θ) {g D : ℕ}
    (hxl : ∀ l, IsIntegral (ring (Function.update τ l (τ l)⁻¹)) (x / τ l ^ g))
    (isIntegralUpdate_3 : ∀ l, IsIntegral (ring (Function.update τ l (τ l)⁻¹)) (θ * (τ l)⁻¹ ^ D)) (i : ℕ) :
    ∃ P : MvPolynomial (Fin n) ℚ, aeval τ P =
      ((Algebra.trace (IntermediateField.adjoin ℚ (Set.range τ)) K (x * θ ^ i) :
        IntermediateField.adjoin ℚ (Set.range τ)) : K) ∧ ∀ l, P.degreeOf l ≤ g + i * D := by
  classical
  have hCircleMapDistinct : ∀ {z : Fin n → K} {ρ : K}, IsIntegral (ring z) ρ → ∀ O : ValuationSubring K,
      (∀ c : ℚ, algebraMap ℚ K c ∈ O) → (∀ i, z i ∈ O) → ρ ∈ O :=
    fun hρ O h1 h2 => xMemO_2 ⟨fun q => by simpa using h1 q, h2⟩ hρ
  have ht := Arithmetic.CompleteVarieties.AlgebraicIndependentMvPolynomial.traceMemAdjoin hτ
    (L := IntermediateField.adjoin ℚ (Set.range τ)) rfl (hCircleMapDistinct (hx.mul (hθ.pow i)))
  rw [Algebra.adjoin_range_eq_range_aeval] at ht
  obtain ⟨P, hP⟩ := ht
  refine ⟨P, hP, fun l => ?_⟩
  apply Arithmetic.CompleteVarieties.AlgebraicIndependentMvPolynomial.degreeOfLeE hτ l
  have hL' : IntermediateField.adjoin ℚ (Set.range τ) =
      IntermediateField.adjoin ℚ (Set.range (Function.update τ l (τ l)⁻¹)) :=
    (Arithmetic.CompleteVarieties.AlgebraicIndependentMvPolynomial.intermediateFieldIdentity_18 τ l).symm
  have hc : (τ l)⁻¹ ^ (g + i * D) ∈ IntermediateField.adjoin ℚ (Set.range τ) :=
    pow_mem (inv_mem (IntermediateField.subset_adjoin ℚ (Set.range τ) (Set.mem_range_self l))) _
  have hf : (x / τ l ^ g) * (θ * (τ l)⁻¹ ^ D) ^ i =
      (⟨_, hc⟩ : IntermediateField.adjoin ℚ (Set.range τ)) • (x * θ ^ i) := by
    rw [Algebra.smul_def, IntermediateField.algebraMap_apply, div_eq_mul_inv, ← inv_pow]
    ring
  have := Arithmetic.CompleteVarieties.AlgebraicIndependentMvPolynomial.traceMemAdjoin
    (Arithmetic.CompleteVarieties.AlgebraicIndependentMvPolynomial.algebraicIndependentUpdate hτ l) hL'
    (hCircleMapDistinct ((hxl l).mul ((isIntegralUpdate_3 l).pow i)))
  rw [hf, map_smul, smul_eq_mul, IntermediateField.coe_mul, ← hP, mul_comm] at this
  exact this

theorem algOfSizeEqTrace {G : ℕ → ℕ} (logHeightInProof_12 : SizeCalculus.ModelCondition G) (hG : ValuationCondition G) {g n : ℕ} {τ : Fin n → K}
    (hτ : AlgebraicIndependent ℚ τ) {θ : K} {W : Polynomial (MvPolynomial (Fin n) ℤ)}
    (hW : MonicSubalgebraMetricCondition τ θ W) (hsizeInProof_2 : NatDegreeBoundedDegreeCondition (G g) W) (hθ : AlgOfSize (G g) τ θ) :
    ∃ k ≤ G g, ∃ δ : Fin k → K, (∀ i, AlgOfSize (G^[6] g) τ (δ i)) ∧ ∀ x, x = ∑ i : Fin k,
      ((Algebra.trace (IntermediateField.adjoin ℚ (Set.range τ)) K (x * θ ^ (i : ℕ)) :
        IntermediateField.adjoin ℚ (Set.range τ)) : K) * δ i := by
  classical
  obtain ⟨hpos, hdegImpl, hD0, hexpImpl⟩ := minpolyDistinct hW
  have hintInProof : IsIntegral (IntermediateField.adjoin ℚ (Set.range τ)) θ := by
    by_contra h; rw [minpoly.eq_zero h] at hpos; simp at hpos
  set P := minpoly (IntermediateField.adjoin ℚ (Set.range τ)) θ with hPdef
  set N := P.natDegree with hXIdentity_2
  have hN : N ≤ G g := hdegImpl.trans hsizeInProof_2.1
  refine ⟨N, hN, fun i => (minpolyDiv (IntermediateField.adjoin ℚ (Set.range τ)) θ).coeff i /
    Polynomial.aeval θ (Polynomial.derivative P), fun i => ?_, hexpImpl⟩
  let w : Option (Fin (N + 1)) → K := fun o =>
    o.elim θ fun j => algebraMap (IntermediateField.adjoin ℚ (Set.range τ)) K (P.coeff j)
  have realInProof_35 : 4 * N + 1 ≤ G^[4] g := by
    have a1 : N + N ≤ G^[2] g := hG.add_memInProof (i := 1) hN hN
    have a2 : (N + N) + (N + N) ≤ G^[3] g := hG.add_memInProof a1 a1
    have a0 : 1 ≤ G^[3] g := by have := hG.addLeMax 3 g; omega
    have a3 : (N + N) + (N + N) + 1 ≤ G^[4] g := hG.add_memInProof a2 a0
    omega
  have hw : ∀ o, AlgOfSize (G^[4] g) τ (w o) := by
    rintro (_ | j)
    · exact algOfSize (hG.powLeSize (i := 1) (by norm_num) le_rfl) hθ
    · exact algOfSizeMinpoly logHeightInProof_12 hG hτ hW hsizeInProof_2 j
  let EB : FieldCharZeroCharZeroQuotData := { K := K, τ := Fin n, y := τ, indep := hτ }
  have hInrMembership : aeval w (∑ j : Fin N, C ((j : ℤ) + 1) * X (some ⟨j + 1, by omega⟩) *
      X none ^ (j : ℕ) :
      MvPolynomial (Option (Fin (N + 1))) ℤ) = Polynomial.aeval θ (Polynomial.derivative P) := by
    rw [polynomialEqRange_7 hpos, Finset.sum_range (fun j => ((j : K) + 1) *
      algebraMap (IntermediateField.adjoin ℚ (Set.range τ)) K (P.coeff (j + 1)) * θ ^ j)]
    simp only [map_sum, map_mul, map_pow, aeval_X, aeval_C, w, Option.elim]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp
  have hsum2 : aeval w (∑ m : Fin (N - i), X (some ⟨i + 1 + m, by omega⟩) * X none ^ (m : ℕ) :
      MvPolynomial (Option (Fin (N + 1))) ℤ) =
      (minpolyDiv (IntermediateField.adjoin ℚ (Set.range τ)) θ).coeff i := by
    rw [minpolyDivEqRange hintInProof, Finset.sum_range (fun m => algebraMap
      (IntermediateField.adjoin ℚ (Set.range τ)) K (P.coeff (i + 1 + m)) * θ ^ m)]
    simp only [map_sum, map_mul, map_pow, aeval_X, w, Option.elim]
    rfl
  have hq := (logHeightInProof_12.2.1 EB (G^[4] g) (Option (Fin (N + 1)))).1 w
    ((minpolyDiv (IntermediateField.adjoin ℚ (Set.range τ)) θ).coeff i /
      Polynomial.aeval θ (Polynomial.derivative P)) hw
    ⟨∑ m : Fin (N - i), X (some ⟨i + 1 + m, by omega⟩) * X none ^ (m : ℕ),
      ∑ j : Fin N, C ((j : ℤ) + 1) * X (some ⟨j + 1, by omega⟩) * X none ^ (j : ℕ), ?_, ?_, ?_, ?_⟩
  · rw [← Function.iterate_succ_apply' G 4 g] at hq
    exact algOfSize (hG.powLeSize (by norm_num) le_rfl) hq
  · have := (boundedDegreeMembership_11 (g := N) (Finset.univ : Finset (Fin (N - i)))
      (fun m : Fin (N - i) => (X (some ⟨i + 1 + m, by omega⟩) * X none ^ (m : ℕ) :
        MvPolynomial (Option (Fin (N + 1))) ℤ))
      fun m _ => boundedDegree_10 (by have := m.2; omega) (boundedDegree_11 (mvPolynomialBound_3 _) (boundedDegree_72 (mvPolynomialBound_3 none) (m : ℕ)))).1
    simp only [Finset.card_univ, Fintype.card_fin] at this
    exact boundedDegree_10 (by omega) this
  · have := (boundedDegreeMembership_11 (g := N + 1 + N) (Finset.univ : Finset (Fin N))
      (fun j : Fin N => (C ((j : ℤ) + 1) * X (some ⟨j + 1, by omega⟩) * X none ^ (j : ℕ) :
        MvPolynomial (Option (Fin (N + 1))) ℤ))
      fun j _ => boundedDegree_10 (by have := j.2; omega) (boundedDegree_11 (boundedDegree_11 (boundedDegreeMvPolynomial_6 (g := N) ((j : ℤ) + 1) (by
        have := j.2
        have h2 : N < 2 ^ N := Nat.lt_two_pow_self
        omega)) (mvPolynomialBound_3 _)) (boundedDegree_72 (mvPolynomialBound_3 none) (j : ℕ)))).1
    simp only [Finset.card_univ, Fintype.card_fin] at this
    exact boundedDegree_10 (by omega) this
  · rw [hInrMembership]; exact hD0
  · rw [hInrMembership, hsum2, mul_div_cancel₀ _ hD0]

theorem algOfSize_78 {G : ℕ → ℕ} (logHeightInProof_12 : SizeCalculus.ModelCondition G) {b n E : ℕ} {τ : Fin n → K}
    (hτ : AlgebraicIndependent ℚ τ) (hb : 1 + n *
        E ≤ b) (hb2 : 2 ≤ b) {δ : K} (hδ : AlgOfSize b τ δ) (α : Fin n → Fin (E + 1)) :
    AlgOfSize (G b) τ ((∏ l, τ l ^ (α l : ℕ)) * δ) := by
  let EB : FieldCharZeroCharZeroQuotData := { K := K, τ := Fin n, y := τ, indep := hτ }
  let w : Option (Fin n) → K := fun o => o.elim δ τ
  have hw : ∀ o, AlgOfSize b EB.y (w o) := by
    rintro (_ | j)
    · exact hδ
    · refine ⟨X none - X (some j), sub_ne_zero.mpr (X_injective.ne (by simp)), ?_, by simp [w, EB]⟩
      rw [sub_eq_add_neg]
      exact boundedDegree_10 (by omega) (boundedDegree_39 (mvPolynomialBound_3 _) (boundedDegree_86 (mvPolynomialBound_3 _)))
  refine (logHeightInProof_12.2.1 EB b (Option (Fin n))).1 w _ hw
    ⟨X none * ∏ l, X (some l) ^ (α l : ℕ), 1, ?_, ?_, by simp, ?_⟩
  · have hp : Bounded (Finset.univ.card * E) (∏ l : Fin n,
      (X (some l) : MvPolynomial (Option (Fin n)) ℤ) ^ (α l : ℕ)) :=
      (boundedDegreeMembership_11 _ _ fun l _ =>
          boundedDegree_10 (by have := (α l).2; simp; omega) (boundedDegree_72 (mvPolynomialBound_3 (some l)) (α l : ℕ))).2
    simp only [Finset.card_univ, Fintype.card_fin] at hp
    exact boundedDegree_10 (by omega) (boundedDegree_11 (mvPolynomialBound_3 none) hp)
  · simpa using boundedDegreeMvPolynomial_6 (σ := Option (Fin n)) (g :=
      b) 1 (by rw [Int.natAbs_one]; exact Nat.one_le_two_pow)
  · simp [w, mul_comm]

end genBasis

theorem genBasis : LiftCondition_175 := by
  intro polynomialInProof_117 G G' hL logHeightInProof_12 leMaxRight g d X hy
  have hG := hL.1
  have hspImpl := genBasis.genInProof X hy
  obtain ⟨θ, W, hW, hsizeInProof_2, hθ⟩ := leMaxRight g X.K X.n X.τ hspImpl
  obtain ⟨k, hk, δ, hδ, hexpImpl⟩ := genBasis.algOfSizeEqTrace logHeightInProof_12 hG X.basis.1 hW hsizeInProof_2 hθ
  have hIsIntegralEqPolynomial_2 := genBasis.isIntegralInProof_131 hW
  set E := g + k * G g with hE
  let e : Fin k × (Fin X.n → Fin (E + 1)) → X.K := fun p => (∏ l, X.τ l ^ ((p.2 l : ℕ))) * δ p.1
  let eqv := Fintype.equivFin (Fin k × (Fin X.n → Fin (E + 1)))
  have hk1Impl : k ≤ G^[1] g := hk
  have hn : X.n ≤ G^[1] g := hspImpl.2.1.trans (hG.bLePow 1 g)
  have hE2Impl : E ≤ G^[3] g := by
    have h1 : k * G g ≤ G^[2] g := hG.mulLeMax (i := 1) hk1Impl le_rfl
    have h2 : g ≤ G^[2] g := hG.bLePow 2 g
    exact hG.add_memInProof h2 h1
  refine ⟨Fintype.card (Fin k × (Fin X.n → Fin (E + 1))), e ∘ eqv.symm, ⟨?_, ?_⟩, ?_⟩
  · simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun]
    have h1 : E + 1 ≤ G^[4] g := hG.add_memInProof hE2Impl (by have := hG.addLeMax 3 g; omega)
    have h2 : (E + 1) ^ X.n ≤ G^[5] g := hG.derivIdealSheafIterate_pow_le h1 (hG.up hn (by norm_num))
    have h3 : k * (E + 1) ^ X.n ≤ G^[6] g := hG.mulLeMax (hG.up hk1Impl (by norm_num)) h2
    exact hL.le h3 (by norm_num)
  · intro p
    have hb : 1 + X.n * E ≤ G^[6] g := by
      have h1 : X.n * E ≤ G^[4] g := hG.mulLeMax (hG.up hn (by norm_num)) hE2Impl
      have h2 : 1 + X.n * E ≤ G^[5] g := hG.add_memInProof (by have := hG.addLeMax 4 g; omega) h1
      exact hG.up h2 (by norm_num)
    exact genBasis.algOfSize (hL.le (i :=
        7) (Function.iterate_succ_apply' G 6 g).ge (by norm_num))
      (genBasis.algOfSize_78 logHeightInProof_12 X.basis.1 hb (by have := hG.addLeMax 6 g; omega)
          (hδ _) _)
  · intro x hx valuationWithZero_4
    have hxl := fun l => genBasis.isIntegralUpdate polynomialInProof_117 X hx g valuationWithZero_4 l
    have isIntegralUpdate_3 := fun l => genBasis.isIntegralUpdate_2 hW (D := G g) (fun j => (hsizeInProof_2.2 j).1) l
      (X.basis.1.ne_zero l)
    rw [hexpImpl x]
    refine Submodule.sum_mem _ fun i _ => ?_
    obtain ⟨P, hP, hdegImpl⟩ := genBasis.aevalEqTrace X.basis.1 hx hIsIntegralEqPolynomial_2 hxl isIntegralUpdate_3 i
    rw [← hP, P.as_sum, map_sum, Finset.sum_mul]
    refine Submodule.sum_mem _ fun a ha => ?_
    have halImpl : ∀ l, a l < E + 1 := fun l => by
      have h1 := (monomial_le_degreeOf l ha).trans (hdegImpl l)
      have h2 : (i : ℕ) * G g ≤ k * G g := Nat.mul_le_mul_right _ i.2.le
      omega
    have hmem : e (i, fun l => ⟨a l, halImpl l⟩) ∈ isUnitGtElim (e ∘ eqv.symm) :=
      Submodule.subset_span ⟨eqv (i, fun l => ⟨a l, halImpl l⟩), by simp⟩
    have : aeval X.τ (monomial a (P.coeff a)) * δ i = P.coeff a • e (i, fun l => ⟨a l, halImpl l⟩) := by
      simp only [e, aeval_monomial, Finsupp.prod_pow, Algebra.smul_def]
      ring
    rw [this]
    exact Submodule.smul_mem _ _ hmem

end Arithmetic.MilnorWood.TupleHeightInequality
