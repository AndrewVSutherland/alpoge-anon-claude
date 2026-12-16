module

public import P.GaloisPrimeEstimates.ResidueCoordinates.IntegralEqSum
public import P.GaloisPrimeEstimates.ResidueCoordinates.ExpIdentity2

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace ArtinLSeries.CoeAddRightZifyTheory.CoeAddRightZifyTheory_2
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : BasisPrimesNeZeroData b c)

def mulSumProdUnivTwo : ℕ := ∑ k ∈ Finset.range G.n, (G.q₀ : ℕ) ^ ((2 * G.e - 1) * k)

def mvPolynomialInProof_5 : ℕ := 2 * G.e * G.n - G.n

theorem addBound_6 : G.n ≤ 2 * G.e * G.n := by
  have := G.oneBound_16
  nlinarith

theorem equivPermEqSingle (hπ : ∀ k, G.π k = ((G.q₀ : ℕ) : 𝓞 L)) :
    G.equivPerm_2 = (((G.q₀ : ℕ) ^ G.n * mulSumProdUnivTwo G : ℕ) : 𝓞 L) := by
  unfold BasisPrimesNeZeroData.equivPerm_2 BasisPrimesNeZeroData.icoInProof mulSumProdUnivTwo
  rw [Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := Finset.mem_range.1 hk
  simp only [hπ, Finset.prod_const, Nat.card_Ico]
  rw [← pow_mul, ← pow_add, ← pow_add]
  congr 1
  have h1 : (2 * G.e - 1) * k = 2 * G.e * k - k := by rw [Nat.sub_mul, one_mul]
  have h2 : k ≤ 2 * G.e * k := by have := G.oneBound_16; nlinarith
  rw [h1]
  generalize 2 * G.e * k = A at *
  omega

theorem coprimeInProof_12 (hn : 0 < G.n) : Nat.Coprime (mulSumProdUnivTwo G) (G.q₀ : ℕ) := by
  unfold mulSumProdUnivTwo
  obtain ⟨n', hn'⟩ : ∃ n', G.n = n' + 1 := ⟨G.n - 1, by omega⟩
  rw [hn', Finset.sum_range_succ', mul_zero, pow_zero]
  have hd : ∀ k ∈ Finset.range n', (G.q₀ : ℕ) ∣ (G.q₀ : ℕ) ^ ((2 * G.e - 1) * (k + 1)) := fun k _ => by
    have : 1 ≤ (2 * G.e - 1) * (k + 1) := by
      have := G.oneBound_16
      exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
    exact dvd_pow_self _ (by omega)
  obtain ⟨Y, hY⟩ := Finset.dvd_sum hd
  rw [hY, add_comm, Nat.coprime_add_mul_left_left]
  exact Nat.coprime_one_left _

theorem matrixIdentity_178 : G.S = (G.q₀ : ℕ) ^ G.n * (G.q₀ : ℕ) ^ mvPolynomialInProof_5 G := by
  unfold BasisPrimesNeZeroData.S mvPolynomialInProof_5
  rw [← pow_add]
  congr 1
  have := addBound_6 G
  omega

theorem mvPolynomialIdentity_580 : G.M 0 = (G.q₀ : ℕ) ^ G.n * ((G.q₀ : ℕ) ^ mvPolynomialInProof_5 G * G.B₀) := by
  unfold BasisPrimesNeZeroData.M
  rw [Nat.sub_zero, ← mul_assoc, ← pow_add]
  congr 2
  have := addBound_6 G
  unfold mvPolynomialInProof_5
  omega

theorem mvPolynomialIdentity_221 {M' : ℕ} (hM : G.M 0 = (G.q₀ : ℕ) ^ G.n * M') : M' = (G.q₀ : ℕ) ^ mvPolynomialInProof_5 G * G.B₀ := by
  have h := (mvPolynomialIdentity_580 G).symm.trans hM
  exact (Nat.eq_of_mul_eq_mul_left (pow_pos G.q₀.2.pos _) h).symm

def rangeInProof_47 (x : ∀ k : ℕ, expIdentity D ((G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - k - 1)) * G.B₀)) (d : D) : ℕ :=
  ∑ k ∈ Finset.range G.n, G.s ^ k * (x k d).val

theorem reprEqRange (ω : MixedSampleSpace) (d : D) :
    b.repr (BasisLamTheory.lam G ω) d = (rangeInProof_47 G (fun k => G.X k ω) d : ℤ) := by
  unfold BasisLamTheory.lam rangeInProof_47
  rw [map_sum, Nat.cast_sum]
  simp only [Finsupp.coe_finset_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e : (G.s : 𝓞 L) ^ k * lieLeNorm b (G.X k ω) = ((G.s ^ k : ℕ) : ℤ) • lieLeNorm b (G.X k ω) := by
    rw [zsmul_eq_mul]
    push_cast
    ring
  rw [e, map_zsmul, Finsupp.smul_apply, smul_eq_mul, reprIdentity]
  push_cast
  ring

theorem topEqRange (hπ : ∀ k, G.π k = ((G.q₀ : ℕ) : 𝓞 L)) (j : ℕ) (ω : MixedSampleSpace) (d : D) :
    BasisLamTheory.top G j ω d = ((rangeInProof_47 G (fun k => G.X k ω) d + (G.q₀ : ℕ) ^ G.n * mulSumProdUnivTwo G * (G.unpairPair j ω d).val +
      G.S * (G.ZcImpl j ω d).val : ℕ) : ZMod (G.M 0)) := by
  unfold BasisLamTheory.top expIdentity_2
  rw [equivPermEqSingle G hπ]
  have e1 : (((G.q₀ : ℕ) ^ G.n * mulSumProdUnivTwo G : ℕ) : 𝓞 L) * lieLeNorm b (G.unpairPair j ω) =
      (((G.q₀ : ℕ) ^ G.n * mulSumProdUnivTwo G : ℕ) : ℤ) • lieLeNorm b (G.unpairPair j ω) := by
    rw [zsmul_eq_mul]
    push_cast
    ring
  have e2 : (G.S : 𝓞 L) * lieLeNorm b (G.ZcImpl j ω) = ((G.S : ℕ) : ℤ) • lieLeNorm b (G.ZcImpl j ω) := by
    rw [zsmul_eq_mul]
    push_cast
    ring
  rw [e1, e2, map_add, map_add, map_zsmul, map_zsmul]
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, reprIdentity, reprEqRange]
  push_cast
  ring

def eCImpl (x : ∀ k : ℕ, expIdentity D ((G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - k - 1)) * G.B₀)) :
    expIdentity D ((G.q₀ : ℕ) ^ G.n) :=
  fun d => (rangeInProof_47 G x d : ZMod ((G.q₀ : ℕ) ^ G.n))

def mvPolynomialBound (M' : ℕ) (x : ∀ k : ℕ, expIdentity D ((G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - k - 1)) * G.B₀)) : expIdentity D M' :=
  fun d => ((rangeInProof_47 G x d / (G.q₀ : ℕ) ^ G.n : ℕ) : ZMod M')

def elimInr_13 (M' : ℕ) (r : expIdentity D G.MatrixTraceCondition) (z : expIdentity D G.B₀) : expIdentity D M' :=
  fun d => ((mulSumProdUnivTwo G * (r d).val + (G.q₀ : ℕ) ^ mvPolynomialInProof_5 G * (z d).val : ℕ) : ZMod M')

theorem zModIdentity_231 (Q B x w : ℕ) :
    (((x % Q + Q * (w % B)) : ℕ) : ZMod (Q * B)) = ((x % Q + Q * w : ℕ) : ZMod (Q * B)) := by
  have hw := Nat.mod_add_div w B
  conv_rhs => rw [← hw]
  push_cast
  rw [show (Q : ZMod (Q * B)) * ((w % B : ℕ) + (B : ZMod (Q * B)) * ((w / B : ℕ) : ZMod (Q * B))) =
      (Q : ZMod (Q * B)) * ((w % B : ℕ) : ZMod (Q * B)) + ((Q * B : ℕ) : ZMod (Q * B)) * ((w / B : ℕ) : ZMod (Q * B)) by
    push_cast; ring, ZMod.natCast_self, zero_mul, add_zero]

theorem elimInrGt_3 (hn : 0 < G.n) {M' : ℕ} [NeZero M'] (hM' : (G.q₀ : ℕ) ^ mvPolynomialInProof_5 G * G.B₀ = M')
    {R : MixedSampleSpace → expIdentity D G.MatrixTraceCondition} {Z : MixedSampleSpace → expIdentity D G.B₀} (h : IsUniformLocal (pairVariables R Z)) :
    IsUniformLocal (fun ω => elimInr_13 G M' (R ω) (Z ω)) := by
  classical
  obtain ⟨hR, hZImpl, hGt_15⟩ := indepIff.mp h
  haveI : NeZero ((G.q₀ : ℕ) ^ mvPolynomialInProof_5 G) := ⟨pow_ne_zero _ G.q₀.2.ne_zero⟩
  set Q := (G.q₀ : ℕ) ^ mvPolynomialInProof_5 G with hQ
  have hsh := Indep.mvPolynomialDvdAeval hZImpl hGt_15.symm fun r : expIdentity D G.MatrixTraceCondition =>
    Equiv.addRight (fun d => ((mulSumProdUnivTwo G * (r d).val / Q : ℕ) : ZMod G.B₀))
  have hdvd : Q ∣ G.MatrixTraceCondition := by
    unfold BasisPrimesNeZeroData.MatrixTraceCondition
    exact Dvd.dvd.mul_right (pow_dvd_pow _ (by unfold mvPolynomialInProof_5; omega)) _
  have hcop : Nat.Coprime (mulSumProdUnivTwo G) Q := (coprimeInProof_12 G hn).pow_right _
  let u : (ZMod Q)ˣ := ZMod.unitOfCoprime (mulSumProdUnivTwo G) hcop
  let φ : expIdentity D G.MatrixTraceCondition →+ expIdentity D Q :=
    { toFun := fun r d => (mulSumProdUnivTwo G : ZMod Q) * ZMod.castHom hdvd (ZMod Q) (r d)
      map_zero' := by funext d; simp
      map_add' := fun r r' => by funext d; simp only [Pi.add_apply, map_add, mul_add] }
  have hasCompactSupportInProof_6 : Function.Surjective φ := by
    intro y
    have hs : Function.Surjective (ZMod.castHom hdvd (ZMod Q)) := ZMod.ringHom_surjective _
    refine ⟨fun d => (hs ((u⁻¹ : (ZMod Q)ˣ) * y d)).choose, funext fun d => ?_⟩
    show (mulSumProdUnivTwo G : ZMod Q) * ZMod.castHom hdvd (ZMod Q) (hs ((u⁻¹ : (ZMod Q)ˣ) * y d)).choose = y d
    rw [(hs _).choose_spec, ← mul_assoc]
    have hu : (u : ZMod Q) = (mulSumProdUnivTwo G : ZMod Q) := ZMod.coe_unitOfCoprime _ _
    rw [← hu, Units.mul_inv, one_mul]
  have hlo : IsUniformLocal (fun ω => φ (R ω)) := hR.comp (cardEqFintypeCardCardSubtype φ hasCompactSupportInProof_6)
  have hind : Indep (fun ω => φ (R ω)) (fun ω => Equiv.addRight
      (fun d => ((mulSumProdUnivTwo G * (R ω d).val / Q : ℕ) : ZMod G.B₀)) (Z ω)) :=
    hsh.2.symm.mono (fun ω ω' e => congrArg φ e) (ExportDependsOnTheory.submoduleInjectiveSubmodule _)
  have pairInProof_27 := indepIff.mpr ⟨hlo, hsh.1, hind⟩
  have hu := ExportDependsOnTheory.submoduleIndep pairInProof_27 (RingEquivCongrModEqOfLtTheory.expIdentity_43 Q G.B₀ M' hM')
  have heq : (fun ω => elimInr_13 G M' (R ω) (Z ω)) = fun ω => RingEquivCongrModEqOfLtTheory.expIdentity_43 Q G.B₀ M' hM'
      (φ (R ω), Equiv.addRight (fun d => ((mulSumProdUnivTwo G * (R ω d).val / Q : ℕ) : ZMod G.B₀)) (Z ω)) := by
    funext ω
    funext d
    rw [RingEquivCongrModEqOfLtTheory.expIdentityEqZMod]
    dsimp only
    have h1 : φ (R ω) d = ((mulSumProdUnivTwo G * (R ω d).val : ℕ) : ZMod Q) := by
      show (mulSumProdUnivTwo G : ZMod Q) * ZMod.castHom hdvd (ZMod Q) (R ω d) = _
      rw [ZMod.castHom_apply, ZMod.cast_eq_val]
      push_cast
      ring
    have h2 : (Equiv.addRight (fun d => ((mulSumProdUnivTwo G * (R ω d).val / Q : ℕ) : ZMod G.B₀)) (Z ω)) d =
        (((Z ω d).val + mulSumProdUnivTwo G * (R ω d).val / Q : ℕ) : ZMod G.B₀) := by
      simp only [Equiv.coe_addRight, Pi.add_apply]
      push_cast
      rw [ZMod.natCast_zmod_val]
    rw [h1, h2, ZMod.val_natCast, ZMod.val_natCast]
    unfold elimInr_13
    subst hM'
    rw [zModIdentity_231]
    simp only [← hQ]
    congr 1
    have h := Nat.mod_add_div (mulSumProdUnivTwo G * (R ω d).val) Q
    zify at h ⊢
    linear_combination -h
  rw [heq]
  exact hu

theorem powDvdSubmodule (k : ℕ) (hk : k < G.n) : (G.q₀ : ℕ) ^ G.n ∣ G.s ^ k * G.submoduleInProof_18 k := by
  unfold BasisPrimesNeZeroData.s BasisPrimesNeZeroData.submoduleInProof_18
  rw [← pow_mul, ← mul_assoc, ← pow_add]
  apply Dvd.dvd.mul_right
  apply pow_dvd_pow
  have he := G.oneBound_16
  have h1 : 2 * G.e * k + 2 * G.e * (G.n - k - 1) = 2 * G.e * (G.n - 1) := by
    rw [← mul_add]
    congr 1
    omega
  have h3 : 2 * (G.n - 1) ≤ 2 * G.e * (G.n - 1) := by nlinarith
  generalize 2 * G.e * k = A at h1 ⊢
  generalize 2 * G.e * (G.n - k - 1) = B at h1 ⊢
  generalize 2 * G.e * (G.n - 1) = C at h1 h3
  omega

def periodPairDerivWeierstrassP_2 (x : ∀ k : Fin G.n, expIdentity D (G.submoduleInProof_18 k)) (d : D) : ℕ := ∑ k : Fin G.n, G.s ^ (k : ℕ) * (x k d).val

def boundedLatticeHomSub_2 : (∀ k : Fin G.n, expIdentity D (G.submoduleInProof_18 k)) →+
    expIdentity D ((G.q₀ : ℕ) ^ G.n) × (∀ k : {k : Fin G.n // 1 ≤ k.1}, expIdentity D (G.submoduleInProof_18 k.1)) where
  toFun x := (fun d => (periodPairDerivWeierstrassP_2 G x d : ZMod ((G.q₀ : ℕ) ^ G.n)), fun k => x k.1)
  map_zero' := by
    refine Prod.ext (funext fun d => ?_) rfl
    simp [periodPairDerivWeierstrassP_2]
  map_add' x y := by
    refine Prod.ext (funext fun d => ?_) rfl
    simp only [periodPairDerivWeierstrassP_2, Pi.add_apply, Prod.fst_add]
    rw [← Nat.cast_add, ← Finset.sum_add_distrib, Nat.cast_sum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ZMod.val_add]
    have hz : ((G.s ^ (k : ℕ) * G.submoduleInProof_18 k : ℕ) : ZMod ((G.q₀ : ℕ) ^ G.n)) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).2 (powDvdSubmodule G k k.2)
    have step1Impl : ((G.s ^ (k : ℕ) * (((x k d).val + (y k d).val) % G.submoduleInProof_18 k) +
        G.s ^ (k : ℕ) * G.submoduleInProof_18 k * (((x k d).val + (y k d).val) / G.submoduleInProof_18 k) : ℕ) : ZMod ((G.q₀ : ℕ) ^ G.n)) =
        ((G.s ^ (k : ℕ) * (((x k d).val + (y k d).val) % G.submoduleInProof_18 k) : ℕ) : ZMod ((G.q₀ : ℕ) ^ G.n)) := by
      rw [Nat.cast_add, Nat.cast_mul (G.s ^ (k : ℕ) * G.submoduleInProof_18 k), hz, zero_mul, add_zero]
    have step2Impl : G.s ^ (k : ℕ) * (((x k d).val + (y k d).val) % G.submoduleInProof_18 k) +
        G.s ^ (k : ℕ) * G.submoduleInProof_18 k * (((x k d).val + (y k d).val) / G.submoduleInProof_18 k) =
        G.s ^ (k : ℕ) * (x k d).val + G.s ^ (k : ℕ) * (y k d).val := by
      rw [mul_assoc, ← mul_add, Nat.mod_add_div, mul_add]
    rw [← step1Impl, step2Impl, Nat.cast_add]

theorem surjectiveInProof_31 (hn : 0 < G.n) : Function.Surjective (boundedLatticeHomSub_2 G) := by
  classical
  haveI : NeZero ((G.q₀ : ℕ) ^ G.n) := ⟨pow_ne_zero _ G.q₀.2.ne_zero⟩
  rintro ⟨e, ofRealMulVec⟩
  let i0 : Fin G.n := ⟨0, hn⟩
  let sumMemSubmodule_2 : expIdentity D ((G.q₀ : ℕ) ^ G.n) := fun d => ∑ k ∈ Finset.univ.erase i0,
    (if h : 1 ≤ k.1 then ((G.s ^ (k : ℕ) * (ofRealMulVec ⟨k, h⟩ d).val : ℕ) : ZMod ((G.q₀ : ℕ) ^ G.n)) else 0)
  let x : ∀ k : Fin G.n, expIdentity D (G.submoduleInProof_18 k) := fun k =>
    if h : 1 ≤ k.1 then ofRealMulVec ⟨k, h⟩ else fun d => (((e d - sumMemSubmodule_2 d).val : ℕ) : ZMod (G.submoduleInProof_18 k))
  refine ⟨x, Prod.ext (funext fun d => ?_) (funext fun kkImpl => ?_)⟩
  · show ((periodPairDerivWeierstrassP_2 G x d : ℕ) : ZMod ((G.q₀ : ℕ) ^ G.n)) = e d
    unfold periodPairDerivWeierstrassP_2
    rw [Nat.cast_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
    have h0 : ((G.s ^ (i0 : ℕ) * (x i0 d).val : ℕ) : ZMod ((G.q₀ : ℕ) ^ G.n)) = e d - sumMemSubmodule_2 d := by
      have hx0 : x i0 = fun d => (((e d - sumMemSubmodule_2 d).val : ℕ) : ZMod (G.submoduleInProof_18 i0)) := dif_neg (by simp [i0])
      rw [hx0]
      have hlt : (e d - sumMemSubmodule_2 d).val < G.submoduleInProof_18 i0 := lt_of_lt_of_le (ZMod.val_lt _)
        (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne _)) (by simpa [i0] using powDvdSubmodule G 0 hn))
      simp only [i0, pow_zero, one_mul]
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, ZMod.natCast_zmod_val]
    have hr : ∑ k ∈ Finset.univ.erase i0, ((G.s ^ (k : ℕ) * (x k d).val : ℕ) : ZMod ((G.q₀ : ℕ) ^ G.n)) =
        sumMemSubmodule_2 d := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hPowEqOneLePow_4 : 1 ≤ k.1 := by
        have hNeInProof : k ≠ i0 := Finset.ne_of_mem_erase hk
        by_contra h
        apply hNeInProof
        ext
        simp only [i0]
        omega
      simp only [x, dif_pos hPowEqOneLePow_4]
    rw [h0, hr, sub_add_cancel]
  · show x kkImpl.1 = ofRealMulVec kkImpl
    simp only [x, dif_pos kkImpl.2]

theorem rangeIdentity_123 (ω : MixedSampleSpace) (d : D) : rangeInProof_47 G (fun k => G.X k ω) d = periodPairDerivWeierstrassP_2 G (fun k => G.X k ω) d :=
  (Fin.sum_univ_eq_sum_range (fun k => G.s ^ k * (G.X k ω d).val) G.n).symm

end ArtinLSeries.CoeAddRightZifyTheory.CoeAddRightZifyTheory_2
