module
public import P.EllipticGaloisImages.WeilRepresentationForms.ModularGroupEqZMod
public import P.EllipticGaloisImages.TorsionQExpansions.PowerSeriesPeriodic
public import P.EllipticGaloisImages.TorsionQExpansions.Isomorphic
public import P.EllipticGaloisImages.KroneckerCongruences.PowIdentity

@[expose] public section

namespace Corollaries

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

variable (p) in
def PowerSeriesCoeffCondition_7 (σ : ℂ ≃+* ℂ) (f g : ℍ → ℂ) : Prop :=
  ∃ (A D : ℕ) (φ : PowerSeries ℂ), 0 < D ∧
    (∀ n, (D : ℂ) * PowerSeries.coeff n φ ∈ subringInProof_6 p) ∧
    HasSumPowerSeriesCondition p A f φ ∧ HasSumPowerSeriesCondition p A g (PowerSeries.map (σ : ℂ →+* ℂ) φ)

omit [Fact p.Prime] in
theorem powerSeriesGt (c : ℂ) : HasSumPowerSeriesCondition p 0 (fun _ => c) (PowerSeries.C c) := by
  intro τ
  rw [pow_zero, one_mul]
  convert hasSum_single (f := fun n =>
    PowerSeries.coeff n (PowerSeries.C c) * Function.Periodic.qParam p τ ^ n) 0
    (fun n hn => by simp [PowerSeries.coeff_C, hn]) using 1
  simp

variable {σ : ℂ ≃+* ℂ}

theorem PowerSeriesCoeffCondition_7.const {c c' : ℂ} {D : ℕ} (hD : 0 < D) (hc : (D : ℂ) * c ∈ subringInProof_6 p)
    (hσ : σ c = c') : PowerSeriesCoeffCondition_7 p σ (fun _ => c) (fun _ => c') := by
  refine ⟨0, D, PowerSeries.C c, hD, fun n => ?_, powerSeriesGt c, ?_⟩
  · rw [PowerSeries.coeff_C]
    split_ifs
    · exact hc
    · simp
  · rw [PowerSeries.map_C]
    simpa [hσ] using powerSeriesGt (p := p) c'

theorem PowerSeriesCoeffCondition_7.computableGt_2 (q : Prop) [Decidable q] {f g : ℍ → ℂ} (h : q → PowerSeriesCoeffCondition_7 p σ f g) :
    PowerSeriesCoeffCondition_7 p σ (fun τ => if q then f τ else 0) (fun τ => if q then g τ else 0) := by
  split_ifs with hq
  · exact h hq
  · exact PowerSeriesCoeffCondition_7.const one_pos (by simp) (map_zero σ)

theorem PowerSeriesCoeffCondition_7.add {f g f' g' : ℍ → ℂ} (h : PowerSeriesCoeffCondition_7 p σ f g)
    (h' : PowerSeriesCoeffCondition_7 p σ f' g') :
    PowerSeriesCoeffCondition_7 p σ (fun τ => f τ + f' τ) (fun τ => g τ + g' τ) := by
  obtain ⟨A, D, φ, hD, hφ, hf, hg⟩ := h
  obtain ⟨A', D', φ', hD', hφ', hf', hg'⟩ := h'
  have hmem : ∀ (a b E n : ℕ) (ψ : PowerSeries ℂ),
      (∀ n, (E : ℂ) * PowerSeries.coeff n ψ ∈ subringInProof_6 p) →
      (b : ℂ) * E * PowerSeries.coeff n (PowerSeries.X ^ a * ψ) ∈ subringInProof_6 p := by
    intro a b E n ψ hψ
    rw [PowerSeries.coeff_X_pow_mul']
    split_ifs
    · rw [mul_assoc]
      exact (subringInProof_6 p).mul_mem (natCast_mem (subringInProof_6 p) b) (hψ _)
    · simp
  refine ⟨A + A', D * D', PowerSeries.X ^ A' * φ + PowerSeries.X ^ A * φ', Nat.mul_pos hD hD',
    fun n => ?_, ?_, ?_⟩
  · rw [map_add, mul_add, Nat.cast_mul]
    refine (subringInProof_6 p).add_mem ?_ ?_
    · rw [mul_comm (D : ℂ)]
      exact hmem A' D' D n φ hφ
    · exact hmem A D D' n φ' hφ'
  · have h2 := hf'.powerSeries_6 A
    rw [Nat.add_comm A' A] at h2
    exact (hf.powerSeries_6 A').add h2
  · have h2 := hg'.powerSeries_6 A
    rw [Nat.add_comm A' A] at h2
    simpa [map_add, map_mul, map_pow, PowerSeries.map_X] using (hg.powerSeries_6 A').add h2

theorem PowerSeriesCoeffCondition_7.mul {f g f' g' : ℍ → ℂ} (h : PowerSeriesCoeffCondition_7 p σ f g)
    (h' : PowerSeriesCoeffCondition_7 p σ f' g') :
    PowerSeriesCoeffCondition_7 p σ (fun τ => f τ * f' τ) (fun τ => g τ * g' τ) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  obtain ⟨A, D, φ, hD, hφ, hf, hg⟩ := h
  obtain ⟨A', D', φ', hD', hφ', hf', hg'⟩ := h'
  refine ⟨A + A', D * D', φ * φ', Nat.mul_pos hD hD', fun n => ?_, hf.mul hp hf', ?_⟩
  · rw [PowerSeries.coeff_mul, Finset.mul_sum]
    refine (subringInProof_6 p).sum_mem fun ijImpl _ => ?_
    rw [Nat.cast_mul, show (D : ℂ) * D' * (PowerSeries.coeff ijImpl.1 φ * PowerSeries.coeff ijImpl.2 φ') =
      (D * PowerSeries.coeff ijImpl.1 φ) * (D' * PowerSeries.coeff ijImpl.2 φ') by ring]
    exact (subringInProof_6 p).mul_mem (hφ _) (hφ' _)
  · simpa [map_mul] using hg.mul hp hg'

theorem PowerSeriesCoeffCondition_7.mprInProof {ι : Type*} (s : Finset ι) {f g : ι → ℍ → ℂ}
    (h : ∀ i ∈ s, PowerSeriesCoeffCondition_7 p σ (f i) (g i)) :
    PowerSeriesCoeffCondition_7 p σ (fun τ => ∑ i ∈ s, f i τ) (fun τ => ∑ i ∈ s, g i τ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using PowerSeriesCoeffCondition_7.const (p := p) (σ := σ) (c := 0) one_pos
      (by simp) (map_zero σ)
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem PowerSeriesCoeffCondition_7.aeval {ι : Type*} (P : MvPolynomial ι ℚ) {x y : ι → ℍ → ℂ}
    (h : ∀ i, PowerSeriesCoeffCondition_7 p σ (x i) (y i)) :
    PowerSeriesCoeffCondition_7 p σ (fun τ => MvPolynomial.aeval (fun i => x i τ) P)
      (fun τ => MvPolynomial.aeval (fun i => y i τ) P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.aeval_C]
    refine PowerSeriesCoeffCondition_7.const a.den_pos ?_ ?_
    · rw [show ((a.den : ℕ) : ℂ) * algebraMap ℚ ℂ a = (a.num : ℂ) by
        rw [eq_ratCast, Rat.cast_def]
        field_simp]
      exact intCast_mem (subringInProof_6 p) _
    · simp [eq_ratCast, map_ratCast]
  | add P Q hP hQ =>
    simp only [map_add]
    exact hP.add hQ
  | mul_X P i hP =>
    simp only [map_mul, MvPolynomial.aeval_X]
    exact hP.mul (h i)

theorem zModEqCexp (n : ℕ) : (ZMod.stdAddChar (n : ZMod p) : ℂ) = zModStdAddChar p ^ n := by
  rw [show (n : ZMod p) = n • (1 : ZMod p) by simp, AddChar.map_nsmul_eq_pow]
  rfl

theorem zModMemSubring_2 (a : ZMod p) : (ZMod.stdAddChar a : ℂ) ∈ subringInProof_6 p := by
  rw [← ZMod.natCast_zmod_val a, zModEqCexp]
  have hζ : zModStdAddChar p ∈ subringInProof_6 p := by
    unfold subringInProof_6 zModStdAddChar
    exact Subring.subset_closure (Set.mem_singleton _)
  exact pow_mem hζ _

theorem zModIdentity_195 {s : ZMod p} (hσ : σ (zModStdAddChar p) = zModStdAddChar p ^ s.val) (a : ZMod p) :
    σ (ZMod.stdAddChar a) = ZMod.stdAddChar (s * a) := by
  rw [← ZMod.natCast_zmod_val a, zModEqCexp, map_pow, hσ, ← pow_mul,
    ← zModEqCexp, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

theorem PowerSeriesCoeffCondition_7.zModGt_72 {s : ZMod p} (hσ : σ (zModStdAddChar p) = zModStdAddChar p ^ s.val)
    (a : ZMod p) :
    PowerSeriesCoeffCondition_7 p σ (fun _ => (ZMod.stdAddChar a : ℂ)) (fun _ => ZMod.stdAddChar (s * a)) :=
  PowerSeriesCoeffCondition_7.const one_pos (by simpa using zModMemSubring_2 a) (zModIdentity_195 hσ a)

theorem mulGt_121 (hE : PrimeZModCondition) (hG : PrimeZModCondition_5) {s : ZMod p} (hs : s ≠ 0)
    (hσ : σ (zModStdAddChar p) = zModStdAddChar p ^ s.val) (k : Fin 3) {u : Fin 2 → ZMod p}
    (hu : u ≠ 0) :
    PowerSeriesCoeffCondition_7 p σ (fun τ => periodPair_2 k p u τ) (fun τ => periodPair_2 k p ![s * u 0, u 1] τ) := by
  have hu' : (![s * u 0, u 1] : Fin 2 → ZMod p) ≠ 0 := by
    intro h0
    apply hu
    ext i
    fin_cases i
    · have h1 := congr_fun h0 0
      simp only [Matrix.cons_val_zero, Pi.zero_apply, mul_eq_zero] at h1
      exact h1.resolve_left hs
    · simpa using congr_fun h0 1
  obtain ⟨β, hβ, hexpImpl⟩ := hE k p u hu
  obtain ⟨β', -, hRingOfIntegersIdentity⟩ := hE k p _ hu'
  have hRootDistinct := hG k p u s σ β β' hu hs hσ hexpImpl hRingOfIntegersIdentity
  have hM : (corollariesInProof_2 k p : ℂ) ≠ 0 := by
    simp [corollariesInProof_2, (Fact.out : p.Prime).ne_zero]
  have hq : HasSumPowerSeriesCondition p p (fun τ => (corollariesInProof_2 k p : ℂ) * periodPair_2 k p u τ)
      (PowerSeries.mk β) := fun τ => by simpa using hexpImpl.2 τ
  have hmapImpl : PowerSeries.map (σ : ℂ →+* ℂ) (PowerSeries.mk β) = PowerSeries.mk β' := by
    ext n
    simp [hRootDistinct]
  have hq' : HasSumPowerSeriesCondition p p (fun τ => (corollariesInProof_2 k p : ℂ) * periodPair_2 k p ![s * u 0, u 1] τ)
      (PowerSeries.map (σ : ℂ →+* ℂ) (PowerSeries.mk β)) := by
    rw [hmapImpl]
    exact fun τ => by simpa using hRingOfIntegersIdentity.2 τ
  refine ⟨p, corollariesInProof_2 k p, PowerSeries.C (corollariesInProof_2 k p : ℂ)⁻¹ * PowerSeries.mk β,
    by simp [corollariesInProof_2, (Fact.out : p.Prime).pos], fun n => ?_, ?_, ?_⟩
  · rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, ← mul_assoc, mul_inv_cancel₀ hM, one_mul]
    exact hβ n
  · simpa [← mul_assoc, inv_mul_cancel₀ hM] using hq.algebraMapInProof_6 (corollariesInProof_2 k p : ℂ)⁻¹
  · rw [map_mul, PowerSeries.map_C]
    simpa [← mul_assoc, inv_mul_cancel₀ hM, map_inv₀, map_natCast] using
      hq'.algebraMapInProof_6 (corollariesInProof_2 k p : ℂ)⁻¹

theorem adjugateIdentity_22 (h : Matrix (Fin 2) (Fin 2) (ZMod p)) (s : ZMod p)
    (v : Fin 2 → ZMod p) :
    (h * !![1, 0; 0, s]).adjugate.mulVec v =
      ![s * (h.adjugate.mulVec v) 0, (h.adjugate.mulVec v) 1] := by
  rw [Matrix.adjugate_mul_distrib, ← Matrix.mulVec_mulVec, Matrix.adjugate_fin_two_of]
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem matrixNeZero_10 (h : GL (Fin 2) (ZMod p)) {v : Fin 2 → ZMod p} (hvImpl : v ≠ 0) :
    (h : Matrix (Fin 2) (Fin 2) (ZMod p)).adjugate.mulVec v ≠ 0 := by
  intro h0
  have hdetImpl : (h : Matrix (Fin 2) (Fin 2) (ZMod p)).det ≠ 0 :=
    (Matrix.isUnits_det_units h).ne_zero
  apply hvImpl
  have := congrArg (fun w => (h : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec w) h0
  simp only [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.mulVec_zero,
    Matrix.smul_mulVec, Matrix.one_mulVec] at this
  exact (smul_eq_zero.mp this).resolve_left hdetImpl

theorem mulGt_109 (hE : PrimeZModCondition) (hG : PrimeZModCondition_5) {s : ZMod p} (hs : s ≠ 0)
    (hσ : σ (zModStdAddChar p) = zModStdAddChar p ^ s.val)
    (f : MvPolynomial (Fin 3 × {v : Fin 2 → ZMod p // v ≠ 0}) ℚ)
    (Y₀ : Matrix (Fin 2) (Fin 2) (ZMod p)) (k : ZMod p) (Y : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    PowerSeriesCoeffCondition_7 p σ (fun τ => zModMatrix_2 f Y₀ k Y τ)
      (fun τ => zModMatrix_2 f Y₀ k (Y * !![1, 0; 0, s]) τ) := by
  have pairInProof_27 : PowerSeriesCoeffCondition_7 p σ (fun τ => zModMatrix_2 f Y₀ k Y τ)
      (fun τ => ∑ h : GL (Fin 2) (ZMod p), if Y = Y₀ * (h : Matrix (Fin 2) (Fin 2) (ZMod p)) then
        ZMod.stdAddChar (s * (k * (h : Matrix (Fin 2) (Fin 2) (ZMod p)).det)) *
          MvPolynomial.aeval (fun lieLeNorm : Fin 3 × {v : Fin 2 → ZMod p // v ≠ 0} =>
            periodPair_2 lieLeNorm.1 p ![s * ((h : Matrix (Fin 2) (Fin 2) (ZMod p)).adjugate.mulVec lieLeNorm.2.1) 0,
              ((h : Matrix (Fin 2) (Fin 2) (ZMod p)).adjugate.mulVec lieLeNorm.2.1) 1] τ) f
        else 0) := by
    unfold zModMatrix_2
    refine PowerSeriesCoeffCondition_7.mprInProof _ fun h _ => PowerSeriesCoeffCondition_7.computableGt_2 _ fun _ => ?_
    exact (PowerSeriesCoeffCondition_7.zModGt_72 hσ _).mul (PowerSeriesCoeffCondition_7.aeval f fun lieLeNorm =>
      mulGt_121 hE hG hs hσ lieLeNorm.1 (matrixNeZero_10 h lieLeNorm.2.2))
  convert pairInProof_27 using 1
  funext τ
  unfold zModMatrix_2
  have hd : (!![1, 0; 0, s] : Matrix (Fin 2) (Fin 2) (ZMod p)).det ≠ 0 := by simp [hs]
  have hDD : (!![1, 0; 0, s] : Matrix (Fin 2) (Fin 2) (ZMod p)) * !![1, 0; 0, s⁻¹] = 1 := by
    rw [Matrix.mul_fin_two, Matrix.one_fin_two]
    simp [hs]
  let d : GL (Fin 2) (ZMod p) := Matrix.GeneralLinearGroup.mkOfDetNeZero _ hd
  rw [← Equiv.sum_comp (Equiv.mulRight d)]
  refine Finset.sum_congr rfl fun h _ => ?_
  have hcoe : ((Equiv.mulRight d h : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) =
      (h : Matrix (Fin 2) (Fin 2) (ZMod p)) * !![1, 0; 0, s] := rfl
  rw [hcoe]
  have hiff : Y * !![1, 0; 0, s] = Y₀ * ((h : Matrix (Fin 2) (Fin 2) (ZMod p)) * !![1, 0; 0, s]) ↔
      Y = Y₀ * (h : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
    rw [← Matrix.mul_assoc]
    constructor
    · intro he
      simpa [Matrix.mul_assoc, hDD] using congrArg (· * !![1, 0; 0, s⁻¹]) he
    · intro he
      rw [he]
  simp only [hiff]
  split_ifs
  · simp only [Matrix.det_mul, adjugateIdentity_22]
    congr 2
    simp only [Matrix.det_fin_two_of, mul_zero, sub_zero]
    ring
  · rfl

theorem zModStdAddCharGt (hE : PrimeZModCondition) (hG : PrimeZModCondition_5) {s : ZMod p}
    (hs : s ≠ 0) (hσ : σ (zModStdAddChar p) = zModStdAddChar p ^ s.val)
    (f : MvPolynomial (Fin 3 × {v : Fin 2 → ZMod p // v ≠ 0}) ℚ)
    (Y₀ : Matrix (Fin 2) (Fin 2) (ZMod p)) (k : ZMod p) (X : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    PowerSeriesCoeffCondition_7 p σ (fun τ => corollariesInProof_23 f Y₀ k X τ) (fun τ => corollariesInProof_23 f Y₀ k X τ) := by
  have pairInProof_27 : PowerSeriesCoeffCondition_7 p σ (fun τ => corollariesInProof_23 f Y₀ k X τ)
      (fun τ => (p : ℂ)⁻¹ * ∑ v : Fin 2 → ZMod p,
        zModMatrix_2 f Y₀ k (!![X 0 0, v 0; X 1 0, v 1] * !![1, 0; 0, s]) τ *
          ZMod.stdAddChar (s * (v 0 * X 1 1 - v 1 * X 0 1))) := by
    simp only [corollariesInProof_23, zModStdAddChar_5]
    refine (PowerSeriesCoeffCondition_7.const (D := p) (Fact.out : p.Prime).pos ?_ ?_).mul
      (PowerSeriesCoeffCondition_7.mprInProof _ fun v _ => (mulGt_109 hE hG hs hσ f Y₀ k _).mul
        (PowerSeriesCoeffCondition_7.zModGt_72 hσ _))
    · rw [mul_inv_cancel₀ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)]
      exact one_mem _
    · simp [map_inv₀, map_natCast]
  convert pairInProof_27 using 1
  funext τ
  simp only [corollariesInProof_23, zModStdAddChar_5]
  congr 1
  let e : (Fin 2 → ZMod p) ≃ (Fin 2 → ZMod p) :=
    { toFun := fun v => s • v
      invFun := fun v => s⁻¹ • v
      left_inv := fun v => by simp [smul_smul, inv_mul_cancel₀ hs]
      right_inv := fun v => by simp [smul_smul, mul_inv_cancel₀ hs] }
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hM : (!![X 0 0, v 0; X 1 0, v 1] * !![1, 0; 0, s] : Matrix (Fin 2) (Fin 2) (ZMod p)) =
      !![X 0 0, (e v) 0; X 1 0, (e v) 1] := by
    simp [e, mul_comm]
  rw [hM]
  congr 2
  simp only [e, Equiv.coe_fn_mk, Pi.smul_apply, smul_eq_mul]
  ring

theorem periodicIdentity_5 (τ : ℍ) :
    Function.Periodic.qParam p ((ModularGroup.T • τ : ℍ) : ℂ) =
      zModStdAddChar p * Function.Periodic.qParam p τ := by
  rw [UpperHalfPlane.modular_T_smul, zModStdAddChar,
    show (1 : ZMod p) = ((1 : ℤ) : ZMod p) by simp, ZMod.stdAddChar_coe]
  simp only [Function.Periodic.qParam, UpperHalfPlane.coe_vadd, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem powerSeriesEqZero_5 {g : ℍ → ℂ} {A : ℕ} {ψ : PowerSeries ℂ}
    (hq : HasSumPowerSeriesCondition p A g ψ) (a : ZMod p)
    (hT : ∀ τ, g (ModularGroup.T • τ) = ZMod.stdAddChar a * g τ) {n : ℕ}
    (hn : (n : ZMod p) - A ≠ a) : PowerSeries.coeff n ψ = 0 := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hNeInProof : ∀ b : ZMod p, (ZMod.stdAddChar b : ℂ) ≠ 0 := fun b => by
    rw [ZMod.stdAddChar_apply]
    exact Circle.coe_ne_zero _
  set c : ℂ := zModStdAddChar p ^ A * ZMod.stdAddChar a with hc
  have hc0 : c ≠ 0 := mul_ne_zero (pow_ne_zero _ (hNeInProof 1)) (hNeInProof a)
  have h2 : HasSumPowerSeriesCondition p A g
      (PowerSeries.mk fun m => PowerSeries.coeff m ψ * zModStdAddChar p ^ m * c⁻¹) := by
    intro τ
    have h1 := (hq (ModularGroup.T • τ)).mul_left c⁻¹
    rw [periodicIdentity_5, hT] at h1
    convert h1 using 1
    · funext m
      rw [PowerSeries.coeff_mk, mul_pow]
      ring
    · rw [show (zModStdAddChar p * Function.Periodic.qParam p τ) ^ A *
          (ZMod.stdAddChar a * g τ) = c * (Function.Periodic.qParam p τ ^ A * g τ) by
        rw [hc, mul_pow]
        ring, ← mul_assoc, inv_mul_cancel₀ hc0, one_mul]
  have huniq := congrArg (PowerSeries.coeff n) (hq.isomorphicImpl hp h2)
  rw [PowerSeries.coeff_mk, eq_mul_inv_iff_mul_eq₀ hc0] at huniq
  by_contra h0
  apply hn
  have hpowImpl : zModStdAddChar p ^ n = c := (mul_left_cancel₀ h0 huniq).symm
  rw [hc, ← zModEqCexp, ← zModEqCexp, ← AddChar.map_add_eq_mul] at hpowImpl
  rw [ZMod.injective_stdAddChar hpowImpl]
  ring

theorem powerSeriesIdentity_53 {g : ℍ → ℂ} {A A' : ℕ} {χ ψ : PowerSeries ℂ}
    (hχ : HasSumPowerSeriesCondition p A g χ) (hψ : HasSumPowerSeriesCondition p A' g ψ)
    (hContinuousOnGt_3 : HasSumPowerSeriesCondition p A' g (PowerSeries.map (σ : ℂ →+* ℂ) ψ)) :
    PowerSeries.map (σ : ℂ →+* ℂ) χ = χ := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have h1 := hψ.powerSeries_6 A
  have h2 := hContinuousOnGt_3.powerSeries_6 A
  rw [Nat.add_comm A' A] at h1 h2
  have e1 := (hχ.powerSeries_6 A').isomorphicImpl hp h1
  have e2 := (hχ.powerSeries_6 A').isomorphicImpl hp h2
  refine mul_left_cancel₀ (pow_ne_zero A' PowerSeries.X_ne_zero) ?_
  calc PowerSeries.X ^ A' * PowerSeries.map (σ : ℂ →+* ℂ) χ
      = PowerSeries.map (σ : ℂ →+* ℂ) (PowerSeries.X ^ A' * χ) := by simp
    _ = PowerSeries.map (σ : ℂ →+* ℂ) (PowerSeries.X ^ A * ψ) := by rw [e1]
    _ = PowerSeries.X ^ A * PowerSeries.map (σ : ℂ →+* ℂ) ψ := by simp
    _ = PowerSeries.X ^ A' * χ := e2.symm

theorem mulEqZ_2 {x : ℂ} (hx : x ∈ subringInProof_6 p)
    (hfix : ∀ (ρ : ℂ ≃+* ℂ) (s : ZMod p), s ≠ 0 → ρ (zModStdAddChar p) = zModStdAddChar p ^ s.val →
      ρ x = x) :
    ∃ z : ℤ, ((p : ℂ) - 1) * x = z := by
  have hx' : x ∈ Algebra.adjoin ℤ {zModStdAddChar p} := by
    rw [Algebra.adjoin_int]
    exact hx
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hx'
  obtain ⟨P, hP⟩ := hx'
  replace hP : Polynomial.aeval (zModStdAddChar p) P = x := hP
  subst hP
  have hsum : ∀ y : ℂ, Polynomial.aeval y P =
      ∑ i ∈ Finset.range (P.natDegree + 1), (P.coeff i : ℂ) * y ^ i := fun y => by
    rw [Polynomial.aeval_eq_sum_range]
    simp [zsmul_eq_mul]
  have hconj : ∀ s : ZMod p, s ≠ 0 → Polynomial.aeval (zModStdAddChar p) P =
      ∑ i ∈ Finset.range (P.natDegree + 1),
        (P.coeff i : ℂ) * ZMod.stdAddChar (s * (i : ZMod p)) := by
    intro s hs
    have hcop : s.val.Coprime p := Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd Fact.out).mpr
      fun hd => hs ((ZMod.val_eq_zero s).mp (Nat.eq_zero_of_dvd_of_lt hd (ZMod.val_lt s))))
    obtain ⟨ρ, hρ⟩ := powIdentity_71 p s.val hcop
    rw [← hfix ρ s hs hρ, hsum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_intCast, map_pow, hρ, ← pow_mul, ← zModEqCexp, Nat.cast_mul,
      ZMod.natCast_zmod_val]
  refine ⟨∑ i ∈ Finset.range (P.natDegree + 1),
    P.coeff i * ((if (i : ZMod p) = 0 then (p : ℤ) else 0) - 1), ?_⟩
  have hcard : ((p : ℂ) - 1) = ((Finset.univ.erase (0 : ZMod p)).card : ℂ) := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card,
      Nat.cast_sub (Fact.out : p.Prime).one_le, Nat.cast_one]
  rw [hcard, ← nsmul_eq_mul, ← Finset.sum_const,
    Finset.sum_congr rfl fun s hs => hconj s (Finset.ne_of_mem_erase hs), Finset.sum_comm]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum, Finset.sum_erase_eq_sub (Finset.mem_univ _),
    AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p)]
  split_ifs <;> simp [ZMod.card]

theorem outPrime_6 (hW : PrimeZModCondition_2) (hE : PrimeZModCondition) (hG : PrimeZModCondition_5)
    (f : MvPolynomial (Fin 3 × {v : Fin 2 → ZMod p // v ≠ 0}) ℚ)
    (Y₀ : Matrix (Fin 2) (Fin 2) (ZMod p)) (k : ZMod p) :
    MatrixZModCondition_2 (corollariesInProof_23 f Y₀ k) := by
  classical
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have pairInProof_27 : ∀ {ρ : ℂ ≃+* ℂ} {s : ZMod p}, s ≠ 0 → ρ (zModStdAddChar p) = zModStdAddChar p ^ s.val →
      ∀ X, PowerSeriesCoeffCondition_7 p ρ (corollariesInProof_23 f Y₀ k X) (corollariesInProof_23 f Y₀ k X) :=
    fun hs hρ X => zModStdAddCharGt hE hG hs hρ f Y₀ k X
  have honeImpl : (RingEquiv.refl ℂ) (zModStdAddChar p) = zModStdAddChar p ^ (1 : ZMod p).val := by
    rw [ZMod.val_one, pow_one]
    rfl
  have h0 : ∀ X : Matrix (Fin 2) (Fin 2) (ZMod p), ∃ (A D : ℕ) (φ : PowerSeries ℂ), 0 < D ∧
      (∀ n, (D : ℂ) * PowerSeries.coeff n φ ∈ subringInProof_6 p) ∧
      HasSumPowerSeriesCondition p A (corollariesInProof_23 f Y₀ k X) φ ∧
      HasSumPowerSeriesCondition p A (corollariesInProof_23 f Y₀ k X)
        (PowerSeries.map ((RingEquiv.refl ℂ : ℂ ≃+* ℂ) : ℂ →+* ℂ) φ) :=
    fun X => pairInProof_27 one_ne_zero honeImpl X
  choose A D φ hD hφ hq _hq' using h0
  set A₀ := ∑ X, A X with hA₀
  set D₀ := ∏ X, D X with hFactorialIdentity
  have hA : ∀ X, A X + (A₀ - A X) = A₀ := fun X =>
    Nat.add_sub_cancel' (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ X))
  set ψ : Matrix (Fin 2) (Fin 2) (ZMod p) → PowerSeries ℂ :=
    fun X => PowerSeries.X ^ (A₀ - A X) * φ X with hDerivativeEqPow
  have hψ : ∀ X, HasSumPowerSeriesCondition p A₀ (corollariesInProof_23 f Y₀ k X) (ψ X) := fun X => by
    have h1 := (hq X).powerSeries_6 (A₀ - A X)
    rwa [hA X] at h1
  have hint : ∀ X n, (D₀ : ℂ) * PowerSeries.coeff n (ψ X) ∈ subringInProof_6 p := by
    intro X n
    obtain ⟨r, hr⟩ := Finset.dvd_prod_of_mem D (Finset.mem_univ X)
    rw [← hFactorialIdentity] at hr
    rw [hr, hDerivativeEqPow, PowerSeries.coeff_X_pow_mul']
    split_ifs
    · rw [Nat.cast_mul, mul_comm (D X : ℂ), mul_assoc]
      exact mul_mem (natCast_mem _ r) (hφ X _)
    · simp
  have hfix : ∀ X n (ρ : ℂ ≃+* ℂ) (s : ZMod p), s ≠ 0 →
      ρ (zModStdAddChar p) = zModStdAddChar p ^ s.val →
      ρ (PowerSeries.coeff n (ψ X)) = PowerSeries.coeff n (ψ X) := by
    intro X n ρ s hs hρ
    obtain ⟨A', -, φ', -, -, h1, h2⟩ := pairInProof_27 hs hρ X
    have h3 := congrArg (PowerSeries.coeff n) (powerSeriesIdentity_53 (hψ X) h1 h2)
    rwa [PowerSeries.coeff_map] at h3
  have hcong : ∀ X (n : ℕ), (n : ZMod p) - A₀ ≠ -X.det → PowerSeries.coeff n (ψ X) = 0 :=
    fun X n hn => powerSeriesEqZero_5 (hψ X) (-X.det)
      (fun τ => modularGroupEqZMod hW f Y₀ k X τ) hn
  let c : ℤ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ := fun m X =>
    if -(A₀ : ℤ) ≤ m then PowerSeries.coeff (m + A₀).toNat (ψ X) else 0
  have hc : ∀ (n : ℕ) X, c ((n : ℤ) - A₀) X = PowerSeries.coeff n (ψ X) := fun n X => by
    simp only [c, show -(A₀ : ℤ) ≤ (n : ℤ) - A₀ by omega, ↓reduceIte, sub_add_cancel,
      Int.toNat_natCast]
  have hW' : ZModDetCondition_2 (corollariesInProof_23 f Y₀ k) A₀ c := by
    intro X
    refine ⟨⟨(hψ X).mDiff hp, fun τ => ?_⟩, fun m hm => ?_, fun m hm => ?_⟩
    · simpa only [hc] using hψ X τ
    · simp only [c, not_le.mpr hm, ↓reduceIte]
    · simp only [c]
      split_ifs with h
      · apply hcong
        have h1 : (((m + A₀).toNat : ℕ) : ℤ) = m + A₀ := Int.toNat_of_nonneg (by omega)
        have h2 := congrArg (Int.cast : ℤ → ZMod p) h1
        push_cast at h2
        rw [h2]
        simpa using hm
      · rfl
  have hd : 0 < (p - 1) * D₀ :=
    Nat.mul_pos (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt) (Finset.prod_pos fun X _ => hD X)
  refine ⟨⟨⟨A₀, c, hW'⟩, fun X τ => modularGroupIdentity_7 hW f Y₀ k X τ⟩, A₀, (p - 1) * D₀, c, hd, hW',
    fun m X => ?_⟩
  simp only [c]
  split_ifs
  · obtain ⟨z, hz⟩ := mulEqZ_2 (hint X (m + A₀).toNat)
      (fun ρ s hs hρ => by rw [map_mul, map_natCast, hfix X _ ρ s hs hρ])
    refine ⟨z, ?_⟩
    rw [eq_div_iff (Nat.cast_ne_zero.mpr hd.ne'), ← hz, Nat.cast_mul,
      Nat.cast_sub (Fact.out : p.Prime).one_le, Nat.cast_one]
    ring
  · exact ⟨0, by simp⟩

end Corollaries
