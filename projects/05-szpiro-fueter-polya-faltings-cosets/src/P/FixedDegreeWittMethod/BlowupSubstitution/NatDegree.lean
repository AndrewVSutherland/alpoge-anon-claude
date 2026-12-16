module
public import P.FixedDegreeWittMethod.BlowupSubstitution.ArithmeticSubmoduleMatrixCondition2

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic.WittVectorMethod.BlowupSubstitution
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField Arithmetic.WittVectorMethod.Core

namespace PsSeparableXTheory

theorem qMemDep {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K] {ω : ι → ℝ} {γ γ' : ℝ}
    {Q : idealMvPowerSeries K dep} (hQ : Q ∈ submoduleDep p dep K ω γ) (h : γ ≤ γ') : Q ∈ submoduleDep p dep K ω γ' :=
  fun _ ha => le_trans (hQ ha) h

theorem relBound_11 {σ : Type} {κ κ' m : ℕ} {J : ℝ} {t : σ → ℚ} (h : ValuationSubmonoidCondition κ m J t) (hκ : κ ≤ κ') :
    ValuationSubmonoidCondition κ' m J t := by
  obtain ⟨H, hH, ⟨hdegImpl, hcoImpl⟩, logHeightLeFinrank⟩ := h
  exact ⟨H, hH, ⟨hdegImpl.trans hκ, hcoImpl⟩, logHeightLeFinrank⟩

theorem renameIdentity_13 {γ ι ι' S : Type} [CommRing S] (c : γ → ℤ) (e : ι → ι') (x : ι' → S) :
    (polynomialAlgebraicNumbers c x).comp (rename (Sum.map id e) : MvPolynomial (γ ⊕ ι) ℤ →ₐ[ℤ] MvPolynomial (γ ⊕ ι') ℤ).toRingHom =
      polynomialAlgebraicNumbers c (fun i => x (e i)) := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [polynomialAlgebraicNumbers]
  · rintro (g | i) <;> simp [polynomialAlgebraicNumbers]

theorem renameEqInl {γ ι ι' S : Type} [CommRing S] (c : γ → ℤ) (e : ι → ι') (x : ι' → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    subInProof_4 c x Θ (a.map (rename (Sum.map id e) : MvPolynomial (γ ⊕ ι) ℤ →ₐ[ℤ] MvPolynomial (γ ⊕ ι') ℤ).toRingHom) =
      subInProof_4 c (fun i => x (e i)) Θ a := by
  rw [subInProof_4, Polynomial.eval₂_map, renameIdentity_13, subInProof_4]

theorem renameIdentity_22 {γ ι ι' S : Type} [CommRing S] (c : γ → ℤ) (e : ι → ι') (x : ι' → S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    (a.map (rename (Sum.map id e) : MvPolynomial (γ ⊕ ι) ℤ →ₐ[ℤ] MvPolynomial (γ ⊕ ι') ℤ).toRingHom).map
      (polynomialAlgebraicNumbers c x) = a.map (polynomialAlgebraicNumbers c fun i => x (e i)) := by
  rw [Polynomial.map_map, renameIdentity_13]

theorem valueEqZero_887 {γ ι S : Type} [CommRing S] (c : γ → ℤ) (x : ι → S) (Θ : S) : subInProof_4 c x Θ 0 = 0 := by
  simp [subInProof_4]

theorem castHomMvPolynomialGt {γ ι L : Type} [Field L] [CharZero L] (c : γ → ℤ) (t : ι → ℚ)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : polynomialAlgebraicNumbers c (fun i => ((t i : ℚ) : L)) P = ((polynomialAlgebraicNumbers c t P : ℚ) : L) := by
  have h : (Rat.castHom L).comp (polynomialAlgebraicNumbers c t) = polynomialAlgebraicNumbers c (fun i => ((t i : ℚ) : L)) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [polynomialAlgebraicNumbers]
    · rintro (g | i) <;> simp [polynomialAlgebraicNumbers]
  exact (RingHom.congr_fun h P).symm

theorem powEqToNat_4 {L : Type} [Field L] {u : L} (hu : u ≠ 0) (z : ℤ) :
    u ^ z = u ^ z.toNat / u ^ (-z).toNat := by
  conv_lhs => rw [← Int.toNat_sub_toNat_neg z]
  rw [zpow_sub₀ hu, zpow_natCast, zpow_natCast]

theorem padicValRatNonneg_4 {q : ℕ} [Fact q.Prime] {v z : ℤ} {x : ℚ} (hvImpl : v ≠ 0)
    (hq : ¬ (q : ℤ) ∣ v) (hz : (z : ℚ) = v * x) : 0 ≤ padicValRat q x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hz0Impl : z ≠ 0 := by
    rintro rfl
    simp [hvImpl, hx] at hz
  have hx' : x = z / v := by
    rw [hz]
    field_simp
  rw [hx', padicValRat.div (by exact_mod_cast hz0Impl) (by exact_mod_cast hvImpl), padicValRat.of_int,
    padicValRat.of_int, padicValInt.eq_zero_of_not_dvd hq]
  simp

theorem logBound_385 (hM : ClsPrimesCondition_2) {v : ℤ} (hvImpl : v ≠ 0) {Ps : Finset Nat.Primes}
    (hPs : ∀ q : Nat.Primes, q ∈ Ps ↔ ((q : ℕ) : ℤ) ∣ v) : ∑ q ∈ Ps, Real.log (q : ℕ) ≤ intLogHeight v := by
  obtain ⟨Ps', -, hScEqLeTrans_4, hsum, -, -⟩ := hM Unit v (fun _ => ()) (fun _ => 0) hvImpl (fun _ _ => Nat.zero_le _)
  have hP : Ps' = Ps := Finset.ext fun q => (hScEqLeTrans_4 q).trans (hPs q).symm
  rw [← hP, ← hsum]
  refine Finset.sum_le_sum fun q hq => ?_
  haveI : Fact (q : ℕ).Prime := ⟨q.2⟩
  have h1 : 1 ≤ padicValInt q v :=
    one_le_padicValNat_of_dvd (Int.natAbs_ne_zero.mpr hvImpl) (Int.natCast_dvd.mp ((hScEqLeTrans_4 q).mp hq))
  have differentiableOnEqExp : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
  calc Real.log (q : ℕ) = 1 * Real.log (q : ℕ) := (one_mul _).symm
    _ ≤ (padicValInt q v : ℝ) * Real.log (q : ℕ) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast h1) differentiableOnEqExp

theorem hnoneHsome {γ Φ B : Type} {s A l c W D₀ : ℕ} {𝓜 : ModelInProof γ s Φ B} {𝒜 : algIcc γ Φ B s A}
    (h : RenameInlCondition 𝓜 l c W D₀ 𝒜) {cp : γ → ℤ} (hH : 𝓜.ValuationConditionConjCondition cp) : 𝒜.ValuationConditionConjCondition cp := by
  obtain ⟨-, hW, hnone, hsome, logHeightLeFinrank⟩ := h
  intro S _ x Θ hD hPolynomialGtAlgebraMap
  obtain ⟨hD', -⟩ := logHeightLeFinrank cp S x Θ
  have hdl := (hD'.mp hD).1
  rw [hW, renameEqInl] at hPolynomialGtAlgebraMap
  obtain ⟨hderImpl, hinv, -⟩ := hH S (fun i => x (.inl i)) Θ
    (fun f => ↑hdl.unit⁻¹ * subInProof_4 cp (fun i => x (.inl i)) Θ (𝓜.el f)) hdl hPolynomialGtAlgebraMap
    (fun f => by rw [← mul_assoc, hdl.mul_val_inv, one_mul])
  refine ⟨?_, ?_⟩
  · rw [hW, Polynomial.derivative_map, renameEqInl]
    exact hderImpl
  · rintro f (_ | i)
    · rw [(hnone f).1, (hnone f).2, valueEqZero_887]
      simp [subInProof_4]
    · rw [(hsome f i).1, (hsome f i).2, renameEqInl, renameEqInl]
      exact (hinv _).2

theorem elimIdentity_61 {γ Φ B : Type} {s A l c W D₀ : ℕ} {𝓜 : ModelInProof γ s Φ B} {𝒜 : algIcc γ Φ B s A}
    (h : RenameInlCondition 𝓜 l c W D₀ 𝒜) (cp : γ → ℤ) (t : Fin s → ℚ) (a : icc_4 B s A × Bool → ℚ)
    {L : Type} [Field L] [NumberField L] (ϑ : L) (hdl : polynomialAlgebraicNumbers cp (fun i => ((t i : ℚ) : L)) 𝓜.dl ≠ 0)
    (ha : ∀ n, a n ≠ 0) (f : icc_4 B s A) :
    (∀ P : L → Prop, ((∀ y, P ((a (f, true) : L) * 𝓜.val cp t ϑ y)) ∧ P (a (f, true) : L) ∧
        P (a (f, false) : L) ∧ ∀ i, P ((a (f, false) : L) ^ (f.addSubmonoidIffCoeff i + f.inlEqOne) * 𝓜.val cp t ϑ (𝓜.inv (𝓜.fr f.1 i))) ∧
          P (𝓜.val cp t ϑ (𝓜.fr f.1 i) * (a (f, false) : L) ^ (-f.addSubmonoidIffCoeff i))) →
      (∀ i, P (𝒜.eisensteinSeriesUpperHalfPlane cp (Sum.elim t a) ϑ f i)) ∧ ∀ i, P (𝒜.toSubmoduleInProof cp (Sum.elim t a) ϑ f i)) ∧
    𝒜.toSubmoduleAlg cp (Sum.elim t a) ϑ f =
      𝓜.val cp t ϑ (𝓜.primrecGtUnpair_2 f.1) ^ l / ((a (f, true) : L) ^ D₀ * (a (f, false) : L) ^ f.minNatAbsInProof l c W) ∧
    𝒜.nodeInProof cp (Sum.elim t a) ϑ f none = 0 ∧
    ∀ i, 𝒜.nodeInProof cp (Sum.elim t a) ϑ f (some i) = polynomialAlgebraicNumbers cp (fun i => ((t i : ℚ) : L)) 𝓜.dl * 𝓜.val cp t ϑ (𝓜.fr f.1 i) := by
  obtain ⟨-, -, hnone, hsome, logHeightLeFinrank⟩ := h
  obtain ⟨hD, hf⟩ := logHeightLeFinrank cp L (AlgImpl.mvPolynomialEqAeval (Sum.elim t a) L) ϑ
  obtain ⟨h1, h2, h3, h4, h5, h6Impl⟩ := hf f
  have hu : ((a (f, false) : ℚ) : L) ≠ 0 := Rat.cast_ne_zero.mpr (ha _)
  have hϖ : ((a (f, true) : ℚ) : L) ≠ 0 := Rat.cast_ne_zero.mpr (ha _)
  have hD0 : polynomialAlgebraicNumbers cp (AlgImpl.mvPolynomialEqAeval (Sum.elim t a) L) 𝒜.D ≠ 0 :=
    (hD.mpr ⟨isUnit_iff_ne_zero.mpr hdl, fun n => isUnit_iff_ne_zero.mpr (Rat.cast_ne_zero.mpr (ha n))⟩).ne_zero
  simp only [AlgImpl.mvPolynomialEqAeval, Sum.elim_inl, Sum.elim_inr] at h1 h2 h3 h4 h5 h6Impl hD0
  have hxi : ∀ i, 𝒜.nodeInProof cp (Sum.elim t a) ϑ f (some i) = subInProof_4 cp (fun i => ((t i : ℚ) : L)) ϑ (𝓜.el (𝓜.fr f.1 i)) := by
    intro i
    rw [AlgImpl.nodeInProof, (hsome f i).2, renameEqInl]
    rfl
  have hy1 : ∀ y, 𝒜.eisensteinSeriesUpperHalfPlane cp (Sum.elim t a) ϑ f (.inl y) = (a (f, true) : L) * 𝓜.val cp t ϑ y := by
    intro y
    simp only [AlgImpl.eisensteinSeriesUpperHalfPlane, AlgImpl.mvPolynomialEqAeval, ModelInProof.val]
    rw [div_eq_iff hD0]
    field_simp
    linear_combination h1 y
  have hy2 : 𝒜.eisensteinSeriesUpperHalfPlane cp (Sum.elim t a) ϑ f (.inr (.inl ())) = (a (f, true) : L) := by
    simp only [AlgImpl.eisensteinSeriesUpperHalfPlane, AlgImpl.mvPolynomialEqAeval]
    rw [div_eq_iff hD0, h2]
    ring
  have hy3Impl : ∀ i, 𝒜.eisensteinSeriesUpperHalfPlane cp (Sum.elim t a) ϑ f (.inr (.inr i)) =
      (a (f, false) : L) ^ (f.addSubmonoidIffCoeff i + f.inlEqOne) * 𝓜.val cp t ϑ (𝓜.inv (𝓜.fr f.1 i)) := by
    intro i
    simp only [AlgImpl.eisensteinSeriesUpperHalfPlane, AlgImpl.mvPolynomialEqAeval, ModelInProof.val]
    rw [powEqToNat_4 hu, div_eq_iff hD0]
    field_simp
    linear_combination h3 i
  have hz1Impl : 𝒜.toSubmoduleInProof cp (Sum.elim t a) ϑ f none = (a (f, false) : L) := by
    simp only [AlgImpl.toSubmoduleInProof, AlgImpl.nodeInProof, (hnone f).2, valueEqZero_887, AlgImpl.mvPolynomialEqAeval]
    rw [div_eq_iff hD0, h5]
    ring
  have hz2 : ∀ i, 𝒜.toSubmoduleInProof cp (Sum.elim t a) ϑ f (some i) =
      𝓜.val cp t ϑ (𝓜.fr f.1 i) * (a (f, false) : L) ^ (-f.addSubmonoidIffCoeff i) := by
    intro i
    rw [AlgImpl.toSubmoduleInProof, hxi]
    simp only [AlgImpl.mvPolynomialEqAeval, ModelInProof.val]
    rw [powEqToNat_4 hu, neg_neg, div_eq_iff hD0]
    field_simp
    linear_combination h6Impl i (subInProof_4 cp (fun i => ((t i : ℚ) : L)) ϑ (𝓜.el (𝓜.fr f.1 i)))
  refine ⟨fun P hP => ⟨?_, ?_⟩, ?_, ?_, fun i => ?_⟩
  · rintro (y | ⟨⟩ | i)
    · rw [hy1]
      exact hP.1 y
    · rw [hy2]
      exact hP.2.1
    · rw [hy3Impl]
      exact (hP.2.2.2 i).1
  · rintro (_ | i)
    · rw [hz1Impl]
      exact hP.2.2.1
    · rw [hz2]
      exact (hP.2.2.2 i).2
  · simp only [AlgImpl.toSubmoduleAlg, AlgImpl.mvPolynomialEqAeval, ModelInProof.val]
    rw [div_pow, div_div, eq_div_iff (mul_ne_zero (pow_ne_zero _ hdl) (mul_ne_zero (pow_ne_zero _ hϖ)
      (pow_ne_zero _ hu))), div_mul_eq_mul_div, div_eq_iff hD0]
    linear_combination h4
  · simp only [AlgImpl.nodeInProof, (hnone f).2, valueEqZero_887]
  · rw [hxi, ModelInProof.val]
    field_simp

theorem subBound_2 (J X subBound_86 : ℝ) (k k' l D₀ c s C₁ W A dg : ℕ) (hk : 0 < k)
    (hl : l = k * ((2 * D₀ + c + s + 3) * C₁ + 3)) (hk' : 1 ≤ k') (hJ0Impl : 0 ≤ J)
    (hbig : (D₀ : ℝ) + W + A * dg ^ 2 ≤ J) (hE : (A : ℝ) * subBound_86 ≤ J) (hX : J / k ≤ X) :
    J / k' ≤ l * X - (2 * (D₀ : ℝ) + c + s + 3) * ((C₁ : ℝ) * J) - D₀ - W - A * (subBound_86 + (dg : ℝ) ^ 2) := by
  have hk0Impl : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hKLeJ : (k : ℝ) * (J / k) = J := by field_simp
  have hSumNeZero : (l : ℝ) * (J / k) ≤ l * X := mul_le_mul_of_nonneg_left hX (Nat.cast_nonneg _)
  have hLamEqDivEqMulInv : (l : ℝ) * (J / k) = (2 * (D₀ : ℝ) + c + s + 3) * ((C₁ : ℝ) * J) + 3 * J := by
    calc (l : ℝ) * (J / k) = ((2 * (D₀ : ℝ) + c + s + 3) * C₁ + 3) * ((k : ℝ) * (J / k)) := by
          rw [hl]
          push_cast
          ring
      _ = _ := by
          rw [hKLeJ]
          ring
  have hDivLeSelfIdentity_6 : J / k' ≤ J := div_le_self hJ0Impl (by exact_mod_cast hk')
  have hA : (A : ℝ) * (subBound_86 + (dg : ℝ) ^ 2) = A * subBound_86 + A * dg ^ 2 := by ring
  linarith

end PsSeparableXTheory

open PsSeparableXTheory in
theorem natDegreeInProof_29 : ArithmeticSubmoduleMatrixCondition_27 := by
  intro hMulLeExp_5 hCF extInProof_4 hIntegrableGtMul hM coreInProof_102
  intro γ Φ B _ _ _ s 𝓜 k hs hk
  obtain ⟨c, D₀, hc, hRootInProof_4⟩ := hCF γ Φ B s 𝓜 hs
  obtain ⟨C₁, J₁, realInProof_89⟩ := extInProof_4 γ Φ B s 𝓜 k hk
  set l : ℕ := k * ((2 * D₀ + c + s + 3) * C₁ + 3) with hl
  set W : ℕ := 2 ^ l * s * (l + c) + c with hW
  set dg : ℕ := k + 1 + 𝓜.W.natDegree + ∑ f, (𝓜.mp f).natDegree with torsionPoints
  obtain ⟨C, hSuccPos⟩ := coreInProof_102 dg (2 ^ l + 1) (Nat.succ_pos _)
  set A : ℕ := W + C * (4 * W + 1) with hA
  set k' : ℕ := k + 2 * C₁ + 1 + 2 * 2 ^ l + A + D₀ + 4 * W with hk'
  have hPolynomialGtAlgebraMap : 0 < W := Nat.lt_of_lt_of_le hc (Nat.le_add_left _ _)
  choose 𝒜 singleMembership_10 h𝒜 using fun singleMembership : icc_4 B s A => hMulLeExp_5 γ Φ B s A l c W D₀ 𝓜 singleMembership
  have hNatDegreeIdentity_12 : ∀ singleMembership, (𝒜 singleMembership).W.natDegree ≤ dg := by
    intro singleMembership
    obtain ⟨-, hWeq, -, -, -⟩ := h𝒜 singleMembership
    rw [hWeq]
    exact Polynomial.natDegree_map_le.trans (by omega)
  have hNatDegreeEqGetD : ∀ singleMembership f i, ((𝒜 singleMembership).idealMvPolynomial f i).natDegree ≤ dg := by
    intro singleMembership f i
    obtain ⟨-, -, hnone, hsome, -⟩ := h𝒜 singleMembership
    rcases i with _ | i
    · rw [(hnone f).1, Polynomial.natDegree_X]
      omega
    · rw [(hsome f i).1]
      refine Polynomial.natDegree_map_le.trans ?_
      have := Finset.single_le_sum (f := fun g => (𝓜.mp g).natDegree) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ (𝓜.fr f.1 i))
      omega
  choose singleMembershipIcc hCoord_3 using fun singleMembership => hSuccPos γ (Fin s) (icc_4 B s A × Bool) (Φ ⊕ Unit ⊕ Fin s) (Option (Fin s))
    (icc_4 B s A) (𝒜 singleMembership) (4 * W) k' (by omega) (hNatDegreeIdentity_12 singleMembership) (hNatDegreeEqGetD singleMembership)
  refine ⟨∑ singleMembership, singleMembershipIcc singleMembership, fun m => ?_⟩
  choose matrixSingleMembership matrixInProof_56 isCoprimeIdeal_4 using fun singleMembership => hCoord_3 singleMembership m
  refine ⟨J₁ + D₀ + W + A * dg ^ 2 + 1 + ∑ singleMembership, matrixSingleMembership singleMembership, A + 1 + ∑ singleMembership, matrixInProof_56 singleMembership, ?_⟩
  intro J cp t E hJImpl hQ logHeightInProof_19 ht hdl hsep hE hGt_9 L _ _ _ ϑ w β τ βi hcard hcardInProof_7 hcardInProof_9 hEvalDerivationEqZero hw hSphereMembership
  have hlpImpl : ∀ x : ℤ, 0 ≤ intLogHeight x := fun x => Real.log_nonneg (le_max_left _ _)
  have hIdealEqBy_2 : ∀ singleMembership, matrixSingleMembership singleMembership ≤ J₁ + D₀ + W + A * dg ^ 2 + 1 + ∑ singleMembership, matrixSingleMembership singleMembership := fun singleMembership =>
    (Finset.single_le_sum (f := matrixSingleMembership) (fun _ _ => Nat.zero_le _) (Finset.mem_univ singleMembership)).trans (Nat.le_add_left _ _)
  have hleInProof : ∀ singleMembership, matrixInProof_56 singleMembership ≤ A + 1 + ∑ singleMembership, matrixInProof_56 singleMembership := fun singleMembership =>
    (Finset.single_le_sum (f := matrixInProof_56) (fun _ _ => Nat.zero_le _) (Finset.mem_univ singleMembership)).trans (Nat.le_add_left _ _)
  have hJ' : (D₀ : ℝ) + W + A * dg ^ 2 + J₁ + 1 ≤ J := by
    refine le_trans ?_ hJImpl
    push_cast
    have : (0 : ℝ) ≤ ∑ singleMembership, (matrixSingleMembership singleMembership : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith
  have hpos : (0 : ℝ) ≤ D₀ + W + A * dg ^ 2 := by positivity
  have hCastNonnegIdentity_31 : (0 : ℝ) ≤ J₁ := Nat.cast_nonneg _
  have hJ1 : (1 : ℝ) ≤ J := by linarith
  have hJ0Impl : (0 : ℝ) ≤ J := by linarith
  have hJ₁ : (J₁ : ℝ) ≤ J := by linarith
  have hbig : (D₀ : ℝ) + W + A * dg ^ 2 ≤ J := by linarith
  have hQ1Impl : (1 : ℝ) ≤ ((A + 1 + ∑ singleMembership, matrixInProof_56 singleMembership : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ A + 1 + ∑ singleMembership, matrixInProof_56 singleMembership by omega)
  have aevalInProof_86 : (A : ℝ) ≤ ((A + 1 + ∑ singleMembership, matrixInProof_56 singleMembership : ℕ) : ℝ) := by exact_mod_cast (show A ≤ A + 1 + ∑ singleMembership, matrixInProof_56 singleMembership by omega)
  have hHsome_3 : ∀ g, intLogHeight (cp g) ≤ J := fun g =>
    le_trans (by simpa using mul_le_mul_of_nonneg_right hQ1Impl (hlpImpl (cp g))) (hQ g)
  have hMulLeExp_5 : (A : ℝ) * intLogHeight E ≤ J := (mul_le_mul_of_nonneg_right aevalInProof_86 (hlpImpl E)).trans hGt_9
  have hkk' : (k : ℝ) ≤ k' := by exact_mod_cast (show k ≤ k' by omega)
  have hHsome_2 : (C₁ : ℝ) ≤ k' := by exact_mod_cast (show C₁ ≤ k' by omega)
  have hAddIdentity_128 : 2 * (C₁ : ℝ) + 1 ≤ k' := by exact_mod_cast (show 2 * C₁ + 1 ≤ k' by omega)
  have hCastNeZeroDistinct_7 : polynomialAlgebraicNumbers cp (fun i => ((t i : ℚ) : L)) 𝓜.dl ≠ 0 := by
    rw [castHomMvPolynomialGt]
    exact_mod_cast hdl
  obtain ⟨-, hinv, oneLeExpExp, -, -⟩ := logHeightInProof_19 L (fun i => ((t i : ℚ) : L)) ϑ (𝓜.val cp t ϑ)
    (isUnit_iff_ne_zero.mpr hCastNeZeroDistinct_7) hEvalDerivationEqZero (fun f => by rw [ModelInProof.val]; field_simp)
  have hLeftNeZeroOfMulEqOneDistinct : ∀ y, 𝓜.val cp t ϑ y ≠ 0 := fun y => left_ne_zero_of_mul_eq_one (hinv y).1
  obtain ⟨v, hv0Impl, hSubmoduleIdentity_5, hIntervalIntegrableEqBy_2⟩ := realInProof_89 J cp t L ϑ hJ₁ hHsome_3 logHeightInProof_19 ht hdl hEvalDerivationEqZero
  obtain ⟨a, Ps, cls, singleMembership, ha, hPs, hAevalIdentity_7, hfi, hineq⟩ := hIntegrableGtMul Φ B s A l c W D₀ (C * (4 * W + 1)) dg L
    (𝓜.val cp t ϑ) 𝓜.inv 𝓜.fr 𝓜.primrecGtUnpair_2 w β τ βi v E ((C₁ : ℝ) * J) hs hPolynomialGtAlgebraMap le_rfl hv0Impl hE hSubmoduleIdentity_5
    (fun y => ⟨(hinv y).1, (hIntervalIntegrableEqBy_2 y).1, (hIntervalIntegrableEqBy_2 y).2 τ⟩) hw
  beta_reduce at hAevalIdentity_7 hfi hineq
  obtain ⟨hcrImpl, hWeq, hnone, hsome, -⟩ := h𝒜 singleMembership
  have hAevalEqAlgebraMap_3 := fun f => elimIdentity_61 (h𝒜 singleMembership) cp t a ϑ hCastNeZeroDistinct_7 (fun n => (ha n).1) f
  have hif : ∀ f : icc_4 B s A, (if (𝒜 singleMembership).multiplicityLeMul f then (C : ℝ) * (((4 * W : ℕ) : ℝ) + 1) else 0) =
      if f.2.1 = 0 then 0 else ((C * (4 * W + 1) : ℕ) : ℝ) := by
    intro f
    cases hb : (𝒜 singleMembership).multiplicityLeMul f
    · simp [(hcrImpl f).mp hb]
    · have : f.2.1 ≠ 0 := fun h0 => by simp [(hcrImpl f).mpr h0] at hb
      simp [this]
  refine relBound_11 (isCoprimeIdeal_4 singleMembership J cp (Sum.elim t a) 1 ?_ ?_ (hnoneHsome (h𝒜 singleMembership) logHeightInProof_19) ?_ ?_ ?_ one_ne_zero ?_
    L ϑ Ps cls w τ (hcard.trans (by omega)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    (Finset.single_le_sum (f := singleMembershipIcc) (fun _ _ => Nat.zero_le _) (Finset.mem_univ singleMembership))
  · exact (by exact_mod_cast hIdealEqBy_2 singleMembership : (matrixSingleMembership singleMembership : ℝ) ≤ _).trans hJImpl
  · exact fun g => (mul_le_mul_of_nonneg_right (by exact_mod_cast hleInProof singleMembership) (hlpImpl _)).trans (hQ g)
  · rintro (i | n)
    · exact (ht i).trans (mul_le_mul_of_nonneg_right hkk' hJ0Impl)
    · have h2 := (ha n).2
      have h3 := mul_le_mul_of_nonneg_right hAddIdentity_128 hJ0Impl
      simp only [Sum.elim_inr]
      linarith
  · obtain ⟨-, -, -, -, logHeightLeFinrank⟩ := h𝒜 singleMembership
    obtain ⟨hD, -⟩ := logHeightLeFinrank cp ℚ (Sum.elim t a) 0
    exact (hD.mpr ⟨isUnit_iff_ne_zero.mpr hdl, fun n => isUnit_iff_ne_zero.mpr (ha n).1⟩).ne_zero
  · rintro f (_ | i)
    · rw [(hnone f).1, Polynomial.map_X]
      exact Polynomial.separable_X
    · rw [(hsome f i).1, renameIdentity_22]
      exact hsep _
  · exact (le_of_eq (by simp [intLogHeight] : intLogHeight 1 = 0)).trans (mul_nonneg (Nat.cast_nonneg _) hJ0Impl)
  · rw [hWeq, renameIdentity_22]
    exact hcardInProof_7
  · rintro f (_ | i)
    · rw [(hnone f).1, Polynomial.map_X]
      exact Polynomial.Splits.X
    · rw [(hsome f i).1, renameIdentity_22]
      exact hcardInProof_9 _
  · rw [hWeq, renameEqInl]
    exact hEvalDerivationEqZero
  · intro f
    rw [(hAevalEqAlgebraMap_3 f).2.1]
    exact div_ne_zero (pow_ne_zero _ (hLeftNeZeroOfMulEqOneDistinct _))
      (mul_ne_zero (pow_ne_zero _ (Rat.cast_ne_zero.mpr (ha _).1)) (pow_ne_zero _ (Rat.cast_ne_zero.mpr (ha _).1)))
  · intro q hq i
    haveI : Fact (q : ℕ).Prime := ⟨q.2⟩
    have hint : IsIntegral ℤ ((((v : ℚ) * t i : ℚ)) : L) := by
      have := (hIntervalIntegrableEqBy_2 (𝓜.fr 𝓜.root i)).1
      rw [oneLeExpExp i] at this
      rw [Rat.cast_mul, Rat.cast_intCast]
      exact this
    obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp
      ((isIntegral_algHom_iff (x := (v : ℚ) * t i) ((Algebra.ofId ℚ L).restrictScalars ℤ)
        (algebraMap ℚ L).injective).mp (by simpa using hint))
    exact padicValRatNonneg_4 hv0Impl (fun h => hq ((hPs q).mpr h)) (by simpa using hz)
  · exact (logBound_385 hM hv0Impl hPs).trans (hSubmoduleIdentity_5.trans (mul_le_mul_of_nonneg_right hHsome_2 hJ0Impl))
  · intro q hq
    obtain ⟨hβ, univInvFun, sinInProof_4⟩ := hAevalIdentity_7 q hq
    have hyz := (hAevalEqAlgebraMap_3 (cls q)).1 (fun y => (w q).valuation L y ≤ 1) univInvFun
    refine ⟨(hw q).1, hyz.1, hyz.2, fun hc0 => ?_⟩
    obtain ⟨hδ, hEImpl⟩ := sinInProof_4 ((hcrImpl (cls q)).mp hc0)
    refine ⟨hδ, ?_⟩
    rintro (_ | j) g hg
    · rw [(hAevalEqAlgebraMap_3 (cls q)).2.2.1, map_zero]
    · rw [(hAevalEqAlgebraMap_3 (cls q)).2.2.2 j, hβ, castHomMvPolynomialGt, map_mul, map_ratCast, (hw q).2 hEImpl j g hg]
  · rw [singleMembership_10 singleMembership]
    intro i
    have hn := ((hAevalEqAlgebraMap_3 singleMembership).1 (fun y => ‖τ y‖ ≤ 1) hfi).1 i
    beta_reduce at hn
    rw [max_eq_left hn, Real.log_one, mul_zero]
    exact hJ0Impl
  · rw [singleMembership_10 singleMembership]
    intro i
    have hn := ((hAevalEqAlgebraMap_3 singleMembership).1 (fun y => ‖τ y‖ ≤ 1) hfi).2 i
    beta_reduce at hn
    rw [max_eq_left hn, Real.log_one, mul_zero]
    exact hJ0Impl
  · rw [singleMembership_10 singleMembership]
    simp only [fun f => (hAevalEqAlgebraMap_3 f).2.1, hif]
    refine le_trans ?_ hineq
    exact subBound_2 J _ (intLogHeight E) k k' l D₀ c s C₁ W A dg hk hl (by omega) hJ0Impl hbig hMulLeExp_5 hSphereMembership
  · intro p _ hp _
    obtain ⟨Q₀, R, hAevalGtElim, hDegreeEqWithBot, hR⟩ := hRootInProof_4 l A (𝒜 singleMembership) (h𝒜 singleMembership) cp logHeightInProof_19 p (by omega) (by omega)
    refine ⟨Q₀, R, hAevalGtElim, qMemDep hDegreeEqWithBot (by exact_mod_cast (show 4 * W ≤ k' by omega)), fun f =>
      ⟨qMemDep (hR f).1 (by exact_mod_cast (show D₀ + 4 * W ≤ k' by omega)), (hR f).2.1, (hR f).2.2⟩⟩

end Arithmetic.WittVectorMethod.BlowupSubstitution
