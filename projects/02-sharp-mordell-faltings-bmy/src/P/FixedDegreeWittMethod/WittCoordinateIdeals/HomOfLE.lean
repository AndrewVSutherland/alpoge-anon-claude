module
public import P.FixedDegreeWittMethod.BlowupSubstitution.Shift

@[expose] public section

noncomputable section
namespace Arithmetic.V.GrowthSteps.PrimeCharPCondition_7
open MvPolynomial WittVectorDegrees ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.WittVectorMethod.CharPAuxiliary Arithmetic.WittVectorMethod.BlowupSubstitution Arithmetic.V.EffectiveForm
open Arithmetic.WittVectorMethod.RationalPointInProof (MatrixCoeffCarrier mvPolynomialWittVector)
open Arithmetic.WittVectorMethod.Core (rowInProof)
open Fintype (card)

section Helpers
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

omit [Fact p.Prime] in
lemma sumIdentity_35 {ι κ S : Type} [Fintype κ] [CommRing S] (J : ι → κ → S)
    (v : elimInr fun _ : ι => m + 1) :
    natDegreeNeEval p m J (X v) = ∑ k, C (J v.1.1 k ^ p ^ v.1.2) * X ⟨(k, v.1.2), v.2⟩ :=
  MvPolynomial.aeval_X _ _

omit [Fact p.Prime] in
lemma coeffEqZero_3 {ι κ S : Type} [Fintype κ] [CommRing S] (J : ι → κ → S) (s : S) :
    natDegreeNeEval p m J (C s : idealMvPowerSeries S fun _ : ι => m + 1) = C s :=
  MvPolynomial.aeval_C _ _

lemma sumIdentity_25 {ι κ μ S : Type} [Fintype κ] [Fintype μ] [CommRing S] [CharP S p]
    (J : ι → κ → S) (B : κ → μ → S) (P : idealMvPowerSeries S fun _ : ι => m + 1) :
    natDegreeNeEval p m B (natDegreeNeEval p m J P) = natDegreeNeEval p m (fun l a => ∑ k, J l k * B k a) P := by
  have : ExpChar S p := ExpChar.prime (Fact.out)
  have h : (natDegreeNeEval p m B).comp (natDegreeNeEval p m J) = natDegreeNeEval p m (fun l a => ∑ k, J l k * B k a) := by
    apply MvPolynomial.algHom_ext
    intro v
    rw [AlgHom.comp_apply, sumIdentity_35, sumIdentity_35, map_sum]
    simp only [map_mul, coeffEqZero_3, sum_pow_char_pow, mul_pow, map_sum, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    erw [sumIdentity_35]
    simp only [Finset.mul_sum]
  exact congrArg (fun φ => φ P) h

omit [Fact p.Prime] in
lemma mvPolynomialIdentity_28 {ι κ S S' : Type} [Fintype κ] [CommRing S] [CommRing S'] (f : S →+* S')
    (J : ι → κ → S) (P : idealMvPowerSeries S fun _ : ι => m + 1) :
    (natDegreeNeEval p m J P).map f = natDegreeNeEval p m (fun l k => f (J l k)) (P.map f) := by
  have h : (MvPolynomial.map f).comp (natDegreeNeEval p m J).toRingHom =
      (natDegreeNeEval p m (fun l k => f (J l k))).toRingHom.comp (MvPolynomial.map f) := by
    apply MvPolynomial.ringHom_ext
    · intro s
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coeffEqZero_3,
        MvPolynomial.map_C]
    · intro v
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, sumIdentity_35,
        MvPolynomial.map_X, map_sum, map_mul, MvPolynomial.map_C, map_pow]
      refine Finset.sum_congr rfl fun k _ => ?_
      exact congrArg _ (MvPolynomial.map_X _ _)
  exact congrArg (fun φ => φ P) h

lemma subfieldIdentity {ι K S S' : Type} [CommRing K] [CommRing S] [CommRing S'] [Algebra K S]
    [Algebra K S'] {dep : ι → ℕ} (f : S →ₐ[K] S') (z : Pt p ι S) (Q : idealMvPowerSeries K dep) :
    f (ev K dep z Q) = ev K dep (Pt.map (f : S →+* S') z) Q := by
  simp only [ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.ev]
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  congr 1

lemma shiftEqAlgebraMap {ι K S S' : Type} [Field K] [CommRing S] [CommRing S'] [Algebra K S]
    [Algebra K S'] (f : S →ₐ[K] S') (x : Pt p ι S) (Q : MatrixCoeffCarrier K (m + 1) ι) :
    (shift p m x Q).map (f : S →+* S') = shift p m (Pt.map (f : S →+* S') x) Q := by
  have h := subfieldIdentity (MvPolynomial.mapAlgHom (σ := elimInr fun _ : ι => m + 1) f)
    (Pt.map (C : S →+* idealMvPowerSeries S fun _ : ι => m + 1) x + aevalIdentity p _ S) Q
  rw [MvPolynomial.mapAlgHom_apply] at h
  have hz : Pt.map ((MvPolynomial.mapAlgHom (σ := elimInr fun _ : ι => m + 1) f :
      idealMvPowerSeries S (fun _ : ι => m + 1) →ₐ[K] idealMvPowerSeries S' fun _ : ι => m + 1) :
      idealMvPowerSeries S (fun _ : ι => m + 1) →+* idealMvPowerSeries S' fun _ : ι => m + 1)
      (Pt.map (C : S →+* idealMvPowerSeries S fun _ : ι => m + 1) x + aevalIdentity p _ S) =
      Pt.map (C : S' →+* idealMvPowerSeries S' fun _ : ι => m + 1) (Pt.map (f : S →+* S') x) + aevalIdentity p _ S' := by
    funext l
    simp only [Pt.map, Pi.add_apply, map_add]
    congr 1
    · refine WittVector.ext fun j => ?_
      simp [WittVector.map_coeff]
    · refine WittVector.ext fun j => ?_
      simp only [WittVector.map_coeff, ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.aevalIdentity, WittVector.coeff_mk]
      split_ifs
      · exact MvPolynomial.map_X _ _
      · simp
  unfold shift
  rw [h, hz]

omit [Fact p.Prime] in
lemma coeffMapCoeffWeightedHomogeneousEq {ι S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (w : ℕ)
    (P : idealMvPowerSeries S fun _ : ι => m + 1) : (zMemRange p m w P).map f = zMemRange p m w (P.map f) := by
  classical
  ext a
  simp only [zMemRange, coeff_map, coeff_weightedHomogeneousComponent]
  split_ifs <;> simp

omit [Fact p.Prime] in
lemma subIdentity_7 {ι S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') {w : ℕ}
    {P : idealMvPowerSeries S fun _ : ι => m + 1} (h : HermiteCondition p m w P) : HermiteCondition p m w (P.map f) :=
  fun a ha => h a (support_map_subset f P ha)

lemma shiftIdentity_4 {ι K S : Type} [Field K] [CommRing S] [Algebra K S] {x y : Pt p ι S}
    (h : ∀ l, ∀ j < m + 1, (x l).coeff j = (y l).coeff j) (Q : MatrixCoeffCarrier K (m + 1) ι) :
    shift p m x Q = shift p m y Q := by
  unfold shift
  congr 1
  apply ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.evalIdentity_5
  intro l
  simp only [Pi.add_apply, map_add]
  congr 1
  ext i
  simp only [Pt.map, WittVector.coeff_truncate, WittVector.map_coeff]
  rw [h l i i.2]

omit [Fact p.Prime] in
lemma aevalIdentityEqElimInr {ι S : Type} [CommRing S] (v : elimInr fun _ : ι => m + 1) :
    (ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.aevalIdentity p (fun _ : ι => m + 1) S v.1.1).coeff v.1.2 = X v := by
  unfold ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.aevalIdentity
  simp only [WittVector.coeff_mk, v.2, ↓reduceDIte]
  rfl

omit [Fact p.Prime] in
lemma depEqMonomial {ι K S : Type} [Field K] [CommRing S] [Algebra K S]
    (I : ProjectiveVarietiesCondition fun _ : ι => m + 1) :
    ev K _ (aevalIdentity p (fun _ : ι => m + 1) S) (monomial I (1 : K)) = monomial I 1 := by
  rw [ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.ev, aeval_monomial, monomial_eq, map_one, one_mul, C_1, one_mul]
  refine Finset.prod_congr rfl fun v _ => ?_
  exact congrArg (· ^ I v) (aevalIdentityEqElimInr (p := p) v)

lemma mvPolynomialEqCoeff_2 {ι K S : Type} [Field K] [CommRing S] [Algebra K S] (x : Pt p ι S)
    (Q : MatrixCoeffCarrier K (m + 1) ι) (a : ProjectiveVarietiesCondition fun _ : ι => m + 1) :
    (shift p m x Q).coeff a = ev K _ x (D p K a Q) := by
  classical
  have key := aevalIdentity_10 (Pt.map (C : S →+* idealMvPowerSeries S fun _ : ι => m + 1) x) (aevalIdentity p _ S) Q
    (subset_refl _)
  have hC : ∀ I, ev K _ (Pt.map (C : S →+* idealMvPowerSeries S fun _ : ι => m + 1) x) (D p K I Q) =
      C (ev K _ x (D p K I Q)) := by
    intro I
    simp only [ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.ev]
    rw [← MvPolynomial.algebraMap_eq, ← aeval_algebraMap_apply]
    congr 1
  rw [shift, key, coeff_sum]
  simp_rw [hC, depEqMonomial, coeff_C_mul, coeff_monomial, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [mem_support_iff, not_not] at h
    rw [pderivIdentity_2, h, map_zero]

lemma supportBound_5 {ι K S : Type} [Field K] [CommRing S] [Algebra K S] [DecidableEq ι]
    (x : Pt p ι S) (Q : MatrixCoeffCarrier K (m + 1) ι) :
    ∀ a ∈ (shift p m x Q).support, ∃ b ∈ Q.support, ∀ l, mapDomainEqDegree p a l ≤ mapDomainEqDegree p b l := by
  intro a ha
  rw [mem_support_iff, mvPolynomialEqCoeff_2] at ha
  have hD : D p K a Q ≠ 0 := fun h => ha (by rw [h, map_zero])
  obtain ⟨a', ha'⟩ := Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp hD)
  obtain ⟨b, hb, hbt⟩ := addIdentity_12 ha'
  exact ⟨b, hb, fun l => by rw [hbt, Pi.add_apply]; exact Nat.le_add_left _ _⟩

lemma coeffEqConstantCoeff_5 {ι K : Type} [Field K] (Q : MatrixCoeffCarrier K (m + 1) ι)
    (a : ProjectiveVarietiesCondition fun _ : ι => m + 1) : Q.coeff a = constantCoeff (D p K a Q) := by
  have h1 : shift p m (0 : Pt p ι K) Q = Q := by
    have h0 : Pt.map (C : K →+* idealMvPowerSeries K fun _ : ι => m + 1) (0 : Pt p ι K) + aevalIdentity p _ K =
        aevalIdentity p _ K := by
      funext l
      simp [Pt.map]
    rw [shift, h0]
    conv_rhs => rw [← AlgHom.id_apply (R := K) Q, ← aeval_X_left]
    simp only [ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.ev]
    congr 2
    funext v
    exact aevalIdentityEqElimInr v
  have h2 := mvPolynomialEqCoeff_2 (p := p) (m := m) (0 : Pt p ι K) Q a
  rw [h1] at h2
  rw [h2]
  simp only [ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.ev, WittVector.zero_coeff, Pi.zero_apply]
  rw [← eval_zero, ← coe_aeval_eq_eval]
  rfl

omit [Fact p.Prime] in
lemma xBound {ι : Type} [DecidableEq ι] (a : ProjectiveVarietiesCondition fun _ : ι => m + 1)
    (v : elimInr fun _ : ι => m + 1) : a v * p ^ v.1.2 ≤ mapDomainEqDegree p a v.1.1 := by
  classical
  rw [mapDomainEqDegree, Finsupp.weight_apply, Finsupp.sum]
  by_cases hvImpl : v ∈ a.support
  · refine le_trans ?_ (Finset.single_le_sum (f := fun u => a u • (if u.1.1 = v.1.1 then
      p ^ u.1.2 else 0)) (fun _ _ => Nat.zero_le _) hvImpl)
    simp
  · rw [Finsupp.notMem_support_iff.mp hvImpl, zero_mul]
    exact Nat.zero_le _

lemma shiftNeZero {ι K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (x : Pt p ι Ω)
    (Q : MatrixCoeffCarrier K (m + 1) ι) (hQ : Q ≠ 0) :
    ∃ w, HermiteCondition p m w (shift p m x Q) ∧ zMemRange p m w (shift p m x Q) ≠ 0 := by
  classical
  have hNeInProof : shift p m x Q ≠ 0 := by
    have hs : Q.support.Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp hQ)
    obtain ⟨t, ht⟩ := Finset.exists_maximal (hs.image (mapDomainEqDegree p))
    obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp ht.1
    have hsupp : ∀ a' ∈ (D p K I Q).support, a' = 0 := by
      intro a' ha'
      obtain ⟨b, hb, hbt⟩ := addIdentity_12 ha'
      have hle : mapDomainEqDegree p I ≤ mapDomainEqDegree p b := fun l => by rw [hbt, Pi.add_apply]; exact Nat.le_add_left _ _
      have hgeImpl := ht.2 (Finset.mem_image_of_mem _ hb) hle
      have hz : ∀ l, mapDomainEqDegree p a' l = 0 := by
        intro l
        have h1 := hgeImpl l
        rw [hbt, Pi.add_apply] at h1
        exact Nat.le_zero.mp (add_le_iff_nonpos_left.mp h1)
      ext v
      by_contra hvImpl
      have h1 := xBound (p := p) a' v
      rw [hz] at h1
      have : 0 < a' v * p ^ v.1.2 :=
        Nat.mul_pos (Nat.pos_of_ne_zero hvImpl) (pow_pos (Fact.out : p.Prime).pos _)
      simp only [Finsupp.coe_zero, Pi.zero_apply] at hvImpl
      omega
    have nextCoeffInProof : D p K I Q = C (Q.coeff I) := by
      ext a
      rw [coeff_C]
      split_ifs with h
      · subst h
        rw [coeffEqConstantCoeff_5 (p := p) (m := m) Q I, constantCoeff_eq]
      · by_contra hc
        exact h (hsupp a (mem_support_iff.mpr hc)).symm
    intro h0
    have h1 : (shift p m x Q).coeff I = 0 := by rw [h0, hahnSeriesEqPowerSeries]
    rw [mvPolynomialEqCoeff_2, nextCoeffInProof] at h1
    simp only [ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.ev, aeval_C] at h1
    exact (mem_support_iff.mp hI) ((map_eq_zero_iff _ (algebraMap K Ω).injective).mp h1)
  have hs : (shift p m x Q).support.Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp hNeInProof)
  obtain ⟨a₀, ha₀, hminImpl⟩ := (shift p m x Q).support.exists_min_image
    (Finsupp.weight (fun v : elimInr (fun _ : ι => m + 1) => depInProof_2 p m v.1.2)) hs
  refine ⟨Finsupp.weight (fun v : elimInr (fun _ : ι => m + 1) => depInProof_2 p m v.1.2) a₀,
    fun a ha => hminImpl a ha, fun h => ?_⟩
  have h1 := congrArg (fun F : idealMvPowerSeries Ω (fun _ : ι => m + 1) => F.coeff a₀) h
  simp only [hahnSeriesEqPowerSeries] at h1
  rw [zMemRange, coeff_weightedHomogeneousComponent] at h1
  simp only [↓reduceIte] at h1
  exact mem_support_iff.mp ha₀ h1

omit [Fact p.Prime] in
lemma sumEqFinsupp_2 {ι : Type} [DecidableEq ι] {dep : ι → ℕ} (a : ProjectiveVarietiesCondition dep)
    (U : Finset ι) :
    ∑ k ∈ U, mapDomainEqDegree p a k =
      Finsupp.weight (fun v : elimInr dep => if v.1.1 ∈ U then p ^ v.1.2 else 0) a := by
  simp only [mapDomainEqDegree, Finsupp.weight_apply, Finsupp.sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [smul_eq_mul, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq]

omit [Fact p.Prime] in
lemma finsuppIdentity_10 {τ : Type} (ω : τ → ℕ) (v : τ) :
    Finsupp.weight ω (Finsupp.single v 1) = ω v := by
  simp [Finsupp.weight_apply, Finsupp.sum_single_index]

lemma finsuppLeAdd {τ S : Type} [CommRing S] (ω : τ → ℕ) {F G : MvPolynomial τ S}
    {c d : ℕ} (hF : ∀ a ∈ F.support, Finsupp.weight ω a ≤ c)
    (hG : ∀ a ∈ G.support, Finsupp.weight ω a ≤ d) :
    ∀ a ∈ (F * G).support, Finsupp.weight ω a ≤ c + d := by
  classical
  intro a ha
  obtain ⟨y, hy, z, hz, rfl⟩ := Finset.mem_add.mp (support_mul F G ha)
  rw [map_add]
  exact add_le_add (hF y hy) (hG z hz)

lemma finsuppLeMul {τ S : Type} [CommRing S] (ω : τ → ℕ) {F : MvPolynomial τ S}
    {c : ℕ} (hF : ∀ a ∈ F.support, Finsupp.weight ω a ≤ c) (n : ℕ) :
    ∀ a ∈ (F ^ n).support, Finsupp.weight ω a ≤ n * c := by
  induction n with
  | zero =>
    intro a ha
    rw [pow_zero, ← C_1, C_apply] at ha
    rw [Finset.mem_singleton.mp (support_monomial_subset ha)]; simp
  | succ n ih =>
    intro a ha
    rw [pow_succ] at ha
    have := finsuppLeAdd ω ih hF a ha
    linarith [this, show (n + 1) * c = n * c + c by ring]

lemma supportLeSum_2 {τ S α : Type} [CommRing S] (ω : τ → ℕ) (s : Finset α)
    (F : α → MvPolynomial τ S) (c : α → ℕ) (hF : ∀ i ∈ s, ∀ a ∈ (F i).support,
      Finsupp.weight ω a ≤ c i) :
    ∀ a ∈ (∏ i ∈ s, F i).support, Finsupp.weight ω a ≤ ∑ i ∈ s, c i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro a ha
    rw [Finset.prod_empty, ← C_1, C_apply] at ha
    rw [Finset.mem_singleton.mp (support_monomial_subset ha)]; simp
  | insert j s hj ih =>
    intro a ha
    rw [Finset.prod_insert hj] at ha
    rw [Finset.sum_insert hj]
    exact finsuppLeAdd ω (hF j (Finset.mem_insert_self j s))
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi)) a ha

lemma supportLeSum {ι κ S : Type} [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    [CommRing S] (J : ι → κ → S) (P : idealMvPowerSeries S fun _ : ι => m + 1) (U : Finset κ) (V : Finset ι)
    (hUV : ∀ l k, k ∈ U → J l k ≠ 0 → l ∈ V) :
    ∀ a ∈ (natDegreeNeEval p m J P).support, ∃ b ∈ P.support, ∑ k ∈ U, mapDomainEqDegree p a k ≤ ∑ l ∈ V, mapDomainEqDegree p b l := by
  classical
  set elimInr_90 : elimInr (fun _ : κ => m + 1) → ℕ := fun v => if v.1.1 ∈ U then p ^ v.1.2 else 0
  set hOneLtIdentity : elimInr (fun _ : ι => m + 1) → ℕ := fun v => if v.1.1 ∈ V then p ^ v.1.2 else 0
  have hX : ∀ v : elimInr (fun _ : ι => m + 1), ∀ a ∈ (natDegreeNeEval p m J (X v)).support,
      Finsupp.weight elimInr_90 a ≤ hOneLtIdentity v := by
    intro v a ha
    simp only [natDegreeNeEval, aeval_X] at ha
    obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.mp (support_sum ha)
    have hk' := support_mul _ _ hk
    obtain ⟨y, hy, z, hz, rfl⟩ := Finset.mem_add.mp hk'
    rw [C_apply] at hy
    have hy0 : y = 0 := Finset.mem_singleton.mp (support_monomial_subset hy)
    change z ∈ (monomial (Finsupp.single _ 1) (1 : S)).support at hz
    have hz0Impl := Finset.mem_singleton.mp (support_monomial_subset hz)
    subst hy0; subst hz0Impl
    rw [zero_add]
    erw [finsuppIdentity_10]
    simp only [elimInr_90, hOneLtIdentity]
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso
      refine h2 (hUV _ _ h1 fun h0 => ?_)
      rw [h0, zero_pow (pow_ne_zero _ (Nat.Prime.ne_zero Fact.out)), C_0, zero_mul] at hk
      simp at hk
    · exact Nat.zero_le _
    · exact le_rfl
  have hmonImpl : ∀ (b : ProjectiveVarietiesCondition fun _ : ι => m + 1) (c : S), ∀ a ∈ (natDegreeNeEval p m J (monomial b c)).support,
      Finsupp.weight elimInr_90 a ≤ Finsupp.weight hOneLtIdentity b := by
    intro b c a ha
    simp only [natDegreeNeEval, aeval_monomial] at ha
    have h1 : ∀ a ∈ (algebraMap S (idealMvPowerSeries S fun _ : κ => m + 1) c).support, Finsupp.weight elimInr_90 a ≤ 0 := by
      intro a ha
      rw [MvPolynomial.algebraMap_eq, C_apply] at ha
      rw [Finset.mem_singleton.mp (support_monomial_subset ha)]; simp
    have h2 := supportLeSum_2 elimInr_90 b.support (fun v => (natDegreeNeEval p m J (X v)) ^ b v) (fun v => b v * hOneLtIdentity v)
      (fun v _ => finsuppLeMul elimInr_90 (hX v) (b v))
    have := finsuppLeAdd elimInr_90 h1 (by simpa [Finsupp.prod, natDegreeNeEval] using h2) a ha
    rw [zero_add] at this
    refine this.trans (le_of_eq ?_)
    rw [Finsupp.weight_apply, Finsupp.sum]
    simp [smul_eq_mul]
  intro a ha
  rw [as_sum P, map_sum] at ha
  obtain ⟨b, hb, hab⟩ := Finset.mem_biUnion.mp (support_sum ha)
  refine ⟨b, hb, ?_⟩
  rw [sumEqFinsupp_2, sumEqFinsupp_2]
  exact hmonImpl b _ a hab

lemma depIdentity {ι : Type} [Fintype ι] [DecidableEq ι] (I : ProjectiveVarietiesCondition fun _ : ι => m + 1) :
    asIdealEqP p (1 : ι → ℝ) I = ((∑ i, mapDomainEqDegree p I i : ℕ) : ℝ) / (p : ℝ) ^ m := by
  rw [show (∑ i, mapDomainEqDegree p I i) = ∑ i ∈ Finset.univ, mapDomainEqDegree p I i from rfl, sumEqFinsupp_2]
  simp only [asIdealEqP, natDegreeBound, Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, one_mul,
    Finset.mem_univ, ite_true, smul_eq_mul, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.Prime.ne_zero Fact.out)
  rw [nsmul_eq_mul, pow_succ, pow_succ, mul_div_mul_right _ _ hp]
  ring

lemma polynomialAeval {σ τ R : Type} [CommSemiring R] {w : σ → ℕ}
    {w' : τ → ℕ} (g : σ → MvPolynomial τ R) (hg : ∀ v, IsWeightedHomogeneous w' (g v) (w v))
    {F : MvPolynomial σ R} {n : ℕ} (hF : IsWeightedHomogeneous w F n) :
    IsWeightedHomogeneous w' (aeval g F) n := by
  classical
  rw [F.as_sum, map_sum]
  apply IsWeightedHomogeneous.sum
  intro a ha
  rw [aeval_monomial, Finsupp.prod]
  have ha' : Finsupp.weight w a = n := hF (mem_support_iff.mp ha)
  have h := (IsWeightedHomogeneous.prod a.support (fun i => g i ^ a i) (fun i => a i • w i)
    (fun i _ => (hg i).pow (a i))).C_mul (F.coeff a)
  convert h using 1
  · rw [algebraMap_eq]
  · rw [← ha', Finsupp.weight_apply, Finsupp.sum]

omit [Fact p.Prime] in
lemma finsuppEqW {ι κ S : Type} [Fintype κ] [CommRing S] (J : ι → κ → S) (w : ℕ)
    (P : idealMvPowerSeries S fun _ : ι => m + 1) :
    ∀ a ∈ (natDegreeNeEval p m J (zMemRange p m w P)).support,
      Finsupp.weight (fun v => depInProof_2 p m v.1.2) a = w := by
  intro a ha
  have hom := polynomialAeval
    (w := fun v : elimInr (fun _ : ι => m + 1) => depInProof_2 p m v.1.2)
    (w' := fun v : elimInr (fun _ : κ => m + 1) => depInProof_2 p m v.1.2)
    (fun v => ∑ k, C (J v.1.1 k ^ p ^ v.1.2) * X (⟨(k, v.1.2), v.2⟩ : elimInr fun _ : κ => m + 1))
    (fun v => by
      apply IsWeightedHomogeneous.sum
      intro k _
      have h := (isWeightedHomogeneous_C
        (fun v : elimInr (fun _ : κ => m + 1) => depInProof_2 p m v.1.2) (J v.1.1 k ^ p ^ v.1.2)).mul
        (isWeightedHomogeneous_X S (fun v : elimInr (fun _ : κ => m + 1) => depInProof_2 p m v.1.2)
          (⟨(k, v.1.2), v.2⟩ : elimInr fun _ : κ => m + 1))
      rw [zero_add] at h
      exact h)
    (weightedHomogeneousComponent_isWeightedHomogeneous w P)
  exact hom (mem_support_iff.mp ha)

def homOfLEImpl (m : ℕ) {μ ν : Type} (e : μ ≃ ν) :
    elimInr (fun _ : μ => m + 1) → elimInr (fun _ : ν => m + 1) :=
  fun v => ⟨(e v.1.1, v.1.2), v.2⟩

lemma injectiveHomOfLE (m : ℕ) {μ ν : Type} (e : μ ≃ ν) :
    Function.Injective (homOfLEImpl m e) := by
  intro v w h
  apply Subtype.ext
  have h' := congrArg (fun z => z.1) h
  simp only [homOfLEImpl, Prod.mk.injEq] at h'
  exact Prod.ext (e.injective h'.1) h'.2

omit [Fact p.Prime] in
lemma renameIdentity_8 {μ ν S : Type} [Fintype μ] [Fintype ν] [CommRing S] (e : μ ≃ ν)
    (a : μ → μ → S) (P : idealMvPowerSeries S fun _ : μ => m + 1) :
    natDegreeNeEval p m (fun i j => a (e.symm i) (e.symm j)) (rename (homOfLEImpl m e) P) =
      rename (homOfLEImpl m e) (natDegreeNeEval p m a P) := by
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply]
  congr 1
  apply MvPolynomial.algHom_ext
  intro v
  simp only [natDegreeNeEval, AlgHom.comp_apply, rename_X, aeval_X, map_sum, map_mul, rename_C]
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  · simp [homOfLEImpl]
  · exact (rename_X (R := S) (homOfLEImpl m e) (⟨(k, v.1.2), v.2⟩ : elimInr fun _ : μ => m + 1)).symm

omit [Fact p.Prime] in
lemma finsuppIdentity_31 {μ ν : Type} [DecidableEq μ] [DecidableEq ν] (e : μ ≃ ν)
    (I : ProjectiveVarietiesCondition fun _ : μ => m + 1) (i : μ) :
    mapDomainEqDegree p (Finsupp.mapDomain (homOfLEImpl m e) I) (e i) = mapDomainEqDegree p I i := by
  unfold mapDomainEqDegree
  induction I using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [Finsupp.mapDomain_add, map_add, map_add, hf, hg]
  | single v n =>
    rw [Finsupp.mapDomain_single]
    simp only [Finsupp.weight_apply]
    rw [Finsupp.sum_single_index, Finsupp.sum_single_index] <;> simp [homOfLEImpl]

lemma coeffIdentity_82 (hT : FromBlocksDetCondition) {μ : Type} [Fintype μ] [DecidableEq μ] {n : ℕ}
    (e : μ ≃ Fin n) {S : Type} [CommRing S] (P : idealMvPowerSeries S fun _ : μ => m + 1)
    (I : ProjectiveVarietiesCondition fun _ : μ => m + 1) (a : μ → μ → S)
    (hI : ∀ I' ∈ P.support, toLex (fun i => mapDomainEqDegree p I' (e.symm i)) ≤
      toLex (fun i => mapDomainEqDegree p I (e.symm i)))
    (ha : ∀ i j, e j < e i → a i j = 0) :
    (natDegreeNeEval p m a P).coeff I = (∏ i, a i i ^ mapDomainEqDegree p I i) * P.coeff I := by
  classical
  have htwImpl : ∀ J : ProjectiveVarietiesCondition fun _ : μ => m + 1,
      mapDomainEqDegree p (Finsupp.mapDomain (homOfLEImpl m e) J) = fun i => mapDomainEqDegree p J (e.symm i) := by
    intro J
    funext i
    simpa using finsuppIdentity_31 (p := p) e J (e.symm i)
  have key := hT p m n S (rename (homOfLEImpl m e) P) (Finsupp.mapDomain (homOfLEImpl m e) I)
    (fun i j => a (e.symm i) (e.symm j)) ?_ ?_
  · rw [renameIdentity_8, coeff_rename_mapDomain _ (injectiveHomOfLE m e),
      coeff_rename_mapDomain _ (injectiveHomOfLE m e)] at key
    rw [key]
    congr 1
    rw [← e.prod_comp]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [finsuppIdentity_31]
  · intro I' hI'
    rw [support_rename_of_injective (injectiveHomOfLE m e), Finset.mem_image] at hI'
    obtain ⟨J, hJImpl, rfl⟩ := hI'
    rw [htwImpl, htwImpl]
    exact hI J hJImpl
  · intro i j hij
    apply ha
    simpa using hij

lemma coeffIdentity_30 (hT : FromBlocksDetCondition) {r' r : ℕ} {S : Type} [CommRing S]
    (P : idealMvPowerSeries S fun _ : Fin r' ⊕ Fin r => m + 1) (I : ProjectiveVarietiesCondition fun _ : Fin r' ⊕ Fin r => m + 1)
    (a : Fin r' ⊕ Fin r → Fin r' ⊕ Fin r → S)
    (hI : ∀ I' ∈ P.support, toLex (fun i => mapDomainEqDegree p I' (finSumFinEquiv.symm i)) ≤
      toLex (fun i => mapDomainEqDegree p I (finSumFinEquiv.symm i)))
    (ha : ∀ i j, finSumFinEquiv j < finSumFinEquiv i → a i j = 0) :
    (natDegreeNeEval p m a P).coeff I = (∏ i, a i i ^ mapDomainEqDegree p I i) * P.coeff I :=
  coeffIdentity_82 hT finSumFinEquiv P I a hI ha


end Helpers

end Arithmetic.V.GrowthSteps.PrimeCharPCondition_7
