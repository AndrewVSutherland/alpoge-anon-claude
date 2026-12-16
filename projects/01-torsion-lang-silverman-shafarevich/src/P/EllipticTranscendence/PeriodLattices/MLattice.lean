import Mathlib
import P.EllipticTranscendence.PeriodLattices.PeriodPair3
import P.EllipticTranscendence.PeriodLattices.LogCondition
import P.EllipticTranscendence.PeriodLattices.PowBoundInlInr
import P.EllipticTranscendence.PeriodLattices.CardTotalDegree
import P.EllipticTranscendence.PeriodLattices.RangeCast
import P.EllipticTranscendence.PeriodLattices.IdealCondition
import P.EllipticTranscendence.PeriodLattices.RangeStepCondition
import P.EllipticTranscendence.PeriodLattices.IntermediateFieldAdjoin
import P.EllipticTranscendence.PeriodLattices.HprimMatrix

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace JInvariantUnlikelyIntersections.G.MaxSynthPendingDepthMemZmultiplesTheory

open WeierstrassCurve.Affine IsogenyEstimates.TranscendenceMethod.U

noncomputable section

def LtImpl (τ : ℂ) (hτ : τ ∈ HsInProof) : PeriodPair :=
  IsogenyEstimates.TranscendenceMethod.Bernoulli'OneBernoulli'ThreeTheory.periodPair_15 1 τ (by simpa using (show 0 < τ.im from hτ))

theorem latticeIffAdd_5 (τ : ℂ) (hτ : τ ∈ HsInProof) (z : ℂ) :
    z ∈ (LtImpl τ hτ).lattice ↔ ∃ m n : ℤ, (m : ℂ) + (n : ℂ) * τ = z := by
  rw [PeriodPair.mem_lattice]
  show (∃ m n : ℤ, (m : ℂ) * 1 + (n : ℂ) * τ = z) ↔ _
  simp only [mul_one]

theorem xIdentity_219 (τ : ℂ) (hτ : τ ∈ HsInProof) (x y : ℤ) (h : (x : ℂ) + (y : ℂ) * τ = 0) :
    x = 0 ∧ y = 0 := by
  have hy : y = 0 := by
    have himImpl := congrArg Complex.im h
    simp only [Complex.add_im, Complex.intCast_im, Complex.mul_im, Complex.intCast_re,
      zero_mul, zero_add, Complex.zero_im, add_zero] at himImpl
    have hτ' : 0 < τ.im := hτ
    rcases mul_eq_zero.mp himImpl with h1 | h1
    · exact_mod_cast h1
    · exact absurd h1 hτ'.ne'
  subst hy
  refine ⟨?_, rfl⟩
  simpa using h

theorem mulMemLattice_12 (L : PeriodPair) (k : ℤ) {z : ℂ} (hz : z ∈ L.lattice) : (k : ℂ) * z ∈ L.lattice := by
  have := L.lattice.smul_mem k hz
  rwa [zsmul_eq_mul] at this

theorem subMemLattice (l : ℂ) (L : PeriodPair) (h : IsogenyEstimates.TranscendenceMethod.lIdentity L (IsogenyEstimates.arrIdentity l) = IsogenyEstimates.f l) (a b : ℂ)
    (e : toAffinePoint_19 L l a = toAffinePoint_19 L l b) : a - b ∈ L.lattice := by
  obtain ⟨haddImpl, hkerImpl, -⟩ := addIffLattice l L h
  rw [← hkerImpl]
  have := haddImpl (a - b) b
  rw [sub_add_cancel, e] at this
  exact add_right_cancel (this.symm.trans (zero_add _).symm)

theorem castIdentity_30 {l m : ℂ} (h : m = l) (P : (IsogenyEstimates.weierstrassCurveSubmodule m).toAffine.Point) (k : ℤ) :
    cast (congrArg (fun m : ℂ => (IsogenyEstimates.weierstrassCurveSubmodule m).toAffine.Point) h) (k • P) =
      k • cast (congrArg (fun m : ℂ => (IsogenyEstimates.weierstrassCurveSubmodule m).toAffine.Point) h) P := by
  subst h
  rfl

theorem unfoldMapZsmulEq (σ : ℂ →+* ℂ) (l : ℂ) (h : σ l = l) (P : (IsogenyEstimates.weierstrassCurveSubmodule l).toAffine.Point)
    (k : ℤ) : toAffinePoint_26 σ l h (k • P) = k • toAffinePoint_26 σ l h P := by
  unfold toAffinePoint_26
  rw [map_zsmul]
  exact castIdentity_30 h _ k

theorem ofRealPosDef (τ : ℂ) (hτ : τ ∈ HsInProof) (a b c : ℤ) (ha : 0 < a)
    (hq : (a : ℂ) * τ ^ 2 + (b : ℂ) * τ + (c : ℂ) = 0) : 0 < c := by
  have hreImpl := congrArg Complex.re hq
  have himImpl := congrArg Complex.im hq
  simp only [Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im, pow_two,
    Complex.add_im, Complex.mul_im, Complex.zero_re, Complex.zero_im] at hreImpl himImpl
  have hy : 0 < τ.im := hτ
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hb : (b : ℝ) = -2 * a * τ.re := by
    have e : ((b : ℝ) + 2 * a * τ.re) * τ.im = 0 := by linear_combination himImpl
    rcases mul_eq_zero.mp e with e | e
    · linarith
    · exact absurd e hy.ne'
  rw [hb] at hreImpl
  have hc : (c : ℝ) = a * τ.re ^ 2 + a * τ.im ^ 2 := by linear_combination hreImpl
  have : (0 : ℝ) < c := by
    rw [hc]
    nlinarith [mul_nonneg ha'.le (sq_nonneg τ.re), mul_pos ha' (mul_pos hy hy)]
  exact_mod_cast this

theorem aDvdN (a n b c : ℤ) (ha : a ≠ 0) (hp : ∀ e : ℤ, e ∣ a → e ∣ b → e ∣ c → IsUnit e)
    (hb : a ∣ n * b) (hc : a ∣ n * c) : a ∣ n := by
  obtain ⟨g, a', n', hg, hcop, rfl, rfl⟩ := Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_left n ha)
  have hg0 : (g : ℤ) ≠ 0 := by exact_mod_cast hg.ne'
  have hcoImpl : IsCoprime a' n' := Int.isCoprime_iff_gcd_eq_one.mpr hcop
  have hb' : a' ∣ n' * b := by
    have : a' * g ∣ (n' * b) * g := by rw [show n' * g * b = n' * b * g by ring] at hb; exact hb
    exact (mul_dvd_mul_iff_right hg0).mp this
  have hc' : a' ∣ n' * c := by
    have : a' * g ∣ (n' * c) * g := by rw [show n' * g * c = n' * c * g by ring] at hc; exact hc
    exact (mul_dvd_mul_iff_right hg0).mp this
  have hu := hp a' (dvd_mul_right a' g) (hcoImpl.dvd_of_dvd_mul_left hb')
    (hcoImpl.dvd_of_dvd_mul_left hc')
  rcases Int.isUnit_iff.mp hu with h1 | h1
  · subst h1
    exact ⟨n', by ring⟩
  · subst h1
    exact ⟨-n', by ring⟩

section Core

variable (τ : ℂ) (hτ : τ ∈ HsInProof) (s : ℂ) (hs : s ≠ 0) (a b c : ℤ)

theorem aDvdT (ha : 0 < a) (t : ℤ) (h : (t : ℂ) * (s / a) ∈ (periodPair_19 (LtImpl τ hτ) s hs).lattice) :
    a ∣ t := by
  rw [periodPairIffLattice_2, latticeIffAdd_5] at h
  obtain ⟨m, n, e⟩ := h
  have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have e' : ((a * m - t : ℤ) : ℂ) + ((a * n : ℤ) : ℂ) * τ = 0 := by
    have : s⁻¹ * ((t : ℂ) * (s / a)) = (t : ℂ) / a := by field_simp
    rw [this] at e
    push_cast
    field_simp at e
    linear_combination e
  obtain ⟨h1, -⟩ := xIdentity_219 τ hτ _ _ e'
  exact ⟨m, by linarith⟩

theorem mulMemLattice_4 (ha : 0 < a) (hp : ∀ e : ℤ, e ∣ a → e ∣ b → e ∣ c → IsUnit e)
    (hq : (a : ℂ) * τ ^ 2 + (b : ℂ) * τ + (c : ℂ) = 0) (z : ℂ)
    (h1 : (a : ℂ) * z ∈ (periodPair_19 (LtImpl τ hτ) s hs).lattice)
    (h2 : ((a : ℂ) * τ) * z ∈ (periodPair_19 (LtImpl τ hτ) s hs).lattice) :
    ∃ k : ℤ, z - (k : ℂ) * (s / a) ∈ (periodPair_19 (LtImpl τ hτ) s hs).lattice := by
  rw [periodPairIffLattice_2, latticeIffAdd_5] at h1 h2
  obtain ⟨m, n, hmn⟩ := h1
  obtain ⟨prodEqMul, n2Impl, hPowEqRpowLeRpow⟩ := h2
  have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have e : ((a * prodEqMul + n * c : ℤ) : ℂ) + ((a * n2Impl - a * m + n * b : ℤ) : ℂ) * τ = 0 := by
    push_cast
    linear_combination (a : ℂ) * hPowEqRpowLeRpow - (a : ℂ) * τ * hmn + (n : ℂ) * hq
  obtain ⟨e1, e2⟩ := xIdentity_219 τ hτ _ _ e
  have hd : a ∣ n := aDvdN a n b c ha.ne' hp ⟨m - n2Impl, by linarith⟩ ⟨-prodEqMul, by linarith⟩
  obtain ⟨n', rfl⟩ := hd
  refine ⟨m, ?_⟩
  rw [periodPairIffLattice_2, latticeIffAdd_5]
  refine ⟨0, n', ?_⟩
  push_cast at hmn ⊢
  have hss : s⁻¹ * s = 1 := inv_mul_cancel₀ hs
  have haaImpl : (a : ℂ) * (a : ℂ)⁻¹ = 1 := mul_inv_cancel₀ ha0
  rw [div_eq_mul_inv]
  linear_combination (a : ℂ)⁻¹ * hmn + ((m : ℂ) * (a : ℂ)⁻¹) * hss + (s⁻¹ * z - (n' : ℂ) * τ) * haaImpl

end Core

theorem mEqLattice (L M M'' : PeriodPair) (u wittVector : ℂ) (hM : LatticeCondition_3 L M u) (latticeConditionM : LatticeCondition_3 L M'' wittVector)
    (mvPolynomialInProof x0 : ℤ) (h1 : wittVector - (mvPolynomialInProof : ℂ) * u ∈ L.lattice) (h2 : u - (x0 : ℂ) * wittVector ∈ L.lattice) :
    M''.lattice = M.lattice := by
  ext z
  rw [latticeConditionM z, hM z]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k * mvPolynomialInProof, ?_⟩
    have e : z - ((k * mvPolynomialInProof : ℤ) : ℂ) * u = (z - (k : ℂ) * wittVector) + (k : ℂ) * (wittVector - (mvPolynomialInProof : ℂ) * u) := by
      push_cast
      ring
    rw [e]
    exact add_mem hk (mulMemLattice_12 L k h1)
  · rintro ⟨k, hk⟩
    refine ⟨k * x0, ?_⟩
    have e : z - ((k * x0 : ℤ) : ℂ) * wittVector = (z - (k : ℂ) * u) + (k : ℂ) * (u - (x0 : ℂ) * wittVector) := by
      push_cast
      ring
    rw [e]
    exact add_mem hk (mulMemLattice_12 L k h2)

theorem wittVectorMemLattice (L : PeriodPair) (u wittVector : ℂ) (a mvPolynomialInProof : ℤ) (ha : 0 < a)
    (hk0Impl : wittVector - (mvPolynomialInProof : ℂ) * u ∈ L.lattice) (hau : (a : ℂ) * u ∈ L.lattice)
    (hinj : ∀ t : ℤ, (t : ℂ) * wittVector ∈ L.lattice → (t : ℂ) * u ∈ L.lattice)
    (hordImpl : ∀ t : ℤ, (t : ℂ) * u ∈ L.lattice → a ∣ t) :
    ∃ x0 : ℤ, u - (x0 : ℂ) * wittVector ∈ L.lattice := by
  obtain ⟨g, k', a', hg, hcop, hk, ha'⟩ :=
    Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_right mvPolynomialInProof ha.ne')
  have hg0 : (g : ℤ) ≠ 0 := by exact_mod_cast hg.ne'
  have hSubtypeDistinct : a' ≠ 0 := by
    rintro rfl
    simp at ha'
    omega
  have h3 : (a' : ℂ) * wittVector ∈ L.lattice := by
    have e : (a' : ℂ) * wittVector = (a' : ℂ) * (wittVector - (mvPolynomialInProof : ℂ) * u) + (k' : ℂ) * ((a : ℂ) * u) := by
      rw [hk, ha']
      push_cast
      ring
    rw [e]
    exact add_mem (mulMemLattice_12 L a' hk0Impl) (mulMemLattice_12 L k' hau)
  have hd := hordImpl a' (hinj a' h3)
  have hg1 : (g : ℤ) = 1 := by
    rw [ha'] at hd
    have : a' * (g : ℤ) ∣ a' * 1 := by simpa using hd
    have h1 : (g : ℤ) ∣ 1 := (mul_dvd_mul_iff_left hSubtypeDistinct).mp this
    have h2 : (0 : ℤ) < g := by exact_mod_cast hg
    exact Int.eq_one_of_dvd_one h2.le h1
  rw [hg1, mul_one] at hk ha'
  subst hk
  subst ha'
  obtain ⟨x, y, hxy⟩ := Int.isCoprime_iff_gcd_eq_one.mpr hcop
  refine ⟨x, ?_⟩
  have e : u - (x : ℂ) * wittVector = (-(x : ℂ)) * (wittVector - (mvPolynomialInProof : ℂ) * u) + (y : ℂ) * ((a : ℂ) * u) := by
    have : (x : ℂ) * mvPolynomialInProof + (y : ℂ) * a = 1 := by exact_mod_cast hxy
    linear_combination (-u) * this
  rw [e]
  have := mulMemLattice_12 L (-x) hk0Impl
  push_cast at this
  exact add_mem this (mulMemLattice_12 L y hau)

end

end JInvariantUnlikelyIntersections.G.MaxSynthPendingDepthMemZmultiplesTheory

namespace JInvariantUnlikelyIntersections.G.MaxSynthPendingDepthMemZmultiplesTheory

open WeierstrassCurve.Affine IsogenyEstimates.TranscendenceMethod.U

noncomputable section

theorem hcoordEachLinearCombination : IntermediateFieldFiniteDimensional_12 := by
  intro F hF τ a b c hτ ha hp hq hRangeNeSubtype
  obtain ⟨l, hAlgebraMapNeZero, hl1Impl, hjl, hcoordEach, hHcoordEachAlgebraMap, hLFDistinct, hF1Impl, hMinpolyIdentity_2⟩ := algebraMapInProof_24 F hF (upperHalfPlaneOfComplex τ) hRangeNeSubtype
  set r : ℂ := 2 * (a : ℂ) * τ + b with hr
  have hr2Impl : r ^ 2 = ((b ^ 2 - 4 * a * c : ℤ) : ℂ) := by
    rw [hr]
    push_cast
    linear_combination (4 * (a : ℂ)) * hq
  have hHcoordEachEqBy : r ^ 2 ∈ hcoordEach := by
    rw [hr2Impl]
    exact intCast_mem hcoordEach _
  obtain ⟨NumberFieldLamCondition, hFactorialBoundIdentity, hHcoordEach_3, hMap_2, hNatDegreeEqComputeDegree⟩ := intermediateFieldAdjoin_32 hcoordEach hF1Impl r hHcoordEachEqBy
  have hMulEqBy_274 : (a : ℂ) * τ ∈ NumberFieldLamCondition := by
    have e : (a : ℂ) * τ = (r - (b : ℂ)) * ((2 : ℤ) : ℂ)⁻¹ := by
      rw [hr]
      push_cast
      ring
    rw [e]
    exact mul_mem (sub_mem hHcoordEach_3 (intCast_mem NumberFieldLamCondition b)) (inv_mem (intCast_mem NumberFieldLamCondition 2))
  have hMInProof_2 : l ∈ NumberFieldLamCondition := hFactorialBoundIdentity hLFDistinct
  obtain ⟨hLNonneg, -, hPeriodPair_2⟩ := IsogenyEstimates.TranscendenceMethod.periodPair_12 l hAlgebraMapNeZero hl1Impl
  obtain ⟨hJ1, hJ2, idealCondition⟩ := JInvariantUnlikelyIntersections.J.idealCondition_4.2.1
  have hMInProof : JInvariantUnlikelyIntersections.P.germInProof (LtImpl τ hτ) = JInvariantUnlikelyIntersections.P.germInProof hLNonneg := by
    rw [hJ2 hLNonneg l hPeriodPair_2, hjl, hJ1 (LtImpl τ hτ) (by show 0 < (τ / 1).im; simpa using (show 0 < τ.im from hτ))]
    show upperHalfPlaneOfComplex (τ / 1) = upperHalfPlaneOfComplex τ
    rw [div_one]
  obtain ⟨s, hs, hsL⟩ := idealCondition _ _ hMInProof
  set L := periodPair_19 (LtImpl τ hτ) s hs with hL
  have hLatticeIdentity_2 : L.lattice = hLNonneg.lattice := by
    ext z
    rw [periodPairIffLattice_2]
    constructor
    · intro h
      have : z ∈ (hLNonneg.lattice : Set ℂ) := by
        rw [hsL]
        exact ⟨s⁻¹ * z, h, mul_inv_cancel_left₀ hs z⟩
      exact this
    · intro h
      have h' : z ∈ (hLNonneg.lattice : Set ℂ) := h
      rw [hsL] at h'
      obtain ⟨y, hy, rfl⟩ := h'
      show s⁻¹ * (s * y) ∈ (LtImpl τ hτ).lattice
      rwa [inv_mul_cancel_left₀ hs]
  have hPolynomialIdentity_6 : IsogenyEstimates.TranscendenceMethod.lIdentity L (IsogenyEstimates.arrIdentity l) = IsogenyEstimates.f l := by
    obtain ⟨e2, e3Impl⟩ := leAntisymmLogEq L hLNonneg hLatticeIdentity_2
    unfold IsogenyEstimates.TranscendenceMethod.lIdentity
    rw [e2, e3Impl]
    exact hPeriodPair_2
  set β : ℂ := (a : ℂ) * τ with hβ
  have inlInProof_57 : 0 < τ.im := hτ
  have hHBound_2 : β ∈ HsInProof := by
    show 0 < ((a : ℂ) * τ).im
    have : ((a : ℂ) * τ).im = (a : ℝ) * τ.im := by simp
    rw [this]
    exact mul_pos (by exact_mod_cast ha) inlInProof_57
  have filterInProof_54 : β ≠ 0 := by
    intro h0
    have : β.im = 0 := by rw [h0]; simp
    exact absurd this (ne_of_gt hHBound_2)
  have hc := ofRealPosDef τ hτ a b c ha hq
  set g : Matrix (Fin 2) (Fin 2) ℤ := !![0, a; -c, -b] with hg
  have hgPImpl : JInvariantUnlikelyIntersections.J.SubgroupCondition g := by
    intro d hd
    have h01Impl := hd 0 1
    have h10Impl := hd 1 0
    have h11Impl := hd 1 1
    simp [hg] at h01Impl h10Impl h11Impl
    exact hp d h01Impl h11Impl h10Impl
  have hgdet : 0 < g.det := by
    rw [hg, Matrix.det_fin_two_of]
    nlinarith
  have hb1 : β * L.ω₁ = (g 0 0 : ℂ) * L.ω₁ + (g 0 1 : ℂ) * L.ω₂ := by
    show (a : ℂ) * τ * (s * 1) = ((0 : ℤ) : ℂ) * (s * 1) + (a : ℂ) * (s * τ)
    push_cast
    ring
  have hb2 : β * L.ω₂ = (g 1 0 : ℂ) * L.ω₁ + (g 1 1 : ℂ) * L.ω₂ := by
    show (a : ℂ) * τ * (s * τ) = ((-c : ℤ) : ℂ) * (s * 1) + ((-b : ℤ) : ℂ) * (s * τ)
    push_cast
    linear_combination s * hq
  obtain ⟨w, hw⟩ := hprimMatrix L β g hgPImpl hgdet hb1 hb2
  have hMulMemLattice_3 : ∀ z ∈ L.lattice, β * z ∈ L.lattice := fun z hz => (hw z).2 ⟨0, by simpa using hz⟩
  have hLogBound_62 : β * w ∈ L.lattice := (hw w).2 ⟨1, by simp⟩
  have hcyc := wInProof powBoundInlInr NumberFieldLamCondition l β hMInProof_2 hMulEqBy_274 filterInProof_54 L hPolynomialIdentity_6 hMulMemLattice_3 w hw
  set u : ℂ := s / a with hu
  have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  set N : ℕ := a.toNat with hN
  have hNa : (N : ℂ) = (a : ℂ) := by
    have : ((N : ℕ) : ℤ) = a := Int.toNat_of_nonneg ha.le
    exact_mod_cast congrArg (fun z : ℤ => (z : ℂ)) this
  have inlInr : 0 < N := by omega
  have hau : (a : ℂ) * u ∈ L.lattice := by
    have e : (a : ℂ) * u = L.ω₁ := by
      show (a : ℂ) * (s / a) = s * 1
      field_simp
    rw [e]
    exact L.ω₁_mem_lattice
  have hNu : (N : ℂ) * u ∈ L.lattice := by rw [hNa]; exact hau
  have hLatticeEqBy : β * u ∈ L.lattice := by
    have e : β * u = L.ω₂ := by
      show (a : ℂ) * τ * (s / a) = s * τ
      field_simp
    rw [e]
    exact L.ω₂_mem_lattice
  obtain ⟨M, hM⟩ := IsogenyEstimates.TranscendenceMethod.ZmultiplesAddOrderOfTheory.latticeIff_3 L u N inlInr hNu
  have hfix : ∀ σ : ℂ →+* ℂ, (∀ z ∈ NumberFieldLamCondition, σ z = z) → σ (JInvariantUnlikelyIntersections.P.germInProof M) = JInvariantUnlikelyIntersections.P.germInProof M := by
    intro σ hIntermediateFieldIdentity_2
    have hAddBound_26 : σ l = l := hIntermediateFieldIdentity_2 l hMInProof_2
    have hArrIdentityIdentity : IsogenyEstimates.TranscendenceMethod.lIdentity L (IsogenyEstimates.arrIdentity (σ l)) = IsogenyEstimates.f (σ l) := by rw [hAddBound_26]; exact hPolynomialIdentity_6
    obtain ⟨haddImpl, hkerImpl, -⟩ := addIffLattice l L hPolynomialIdentity_6
    obtain ⟨-, hkerImpl_2, hMvPolynomialEqBy_5⟩ := addIffLattice (σ l) L hArrIdentityIdentity
    obtain ⟨wittVector, hu3⟩ := hMvPolynomialEqBy_5 (toAffinePoint_15 σ l (toAffinePoint_19 L l u))
    have hWittVectorIdentity_13 : toAffinePoint_26 σ l hAddBound_26 (toAffinePoint_19 L l u) = toAffinePoint_19 L l wittVector := wIdentity_28 σ l hAddBound_26 L _ wittVector hu3.symm
    obtain ⟨j, hj⟩ := (hw u).1 hLatticeEqBy
    have hIsUnitEqMatrix : toAffinePoint_19 L l u = j • toAffinePoint_19 L l w := by
      have e : u = (j : ℂ) * w + (u - (j : ℂ) * w) := by ring
      rw [e, haddImpl, mulIdentity_259 l L hPolynomialIdentity_6, (hkerImpl _).2 hj, add_zero]
    obtain ⟨i, hi⟩ := AddSubgroup.mem_zmultiples_iff.mp (hcyc σ hIntermediateFieldIdentity_2)
    have hWittVectorEqMul : toAffinePoint_19 L l wittVector = toAffinePoint_19 L l (((j * i : ℤ) : ℂ) * w) := by
      rw [← hWittVectorIdentity_13, hIsUnitEqMatrix, unfoldMapZsmulEq, ← hi, smul_smul]
      exact (mulIdentity_259 l L hPolynomialIdentity_6 (j * i) w).symm
    have hPowEqPowPos_15 := subMemLattice l L hPolynomialIdentity_6 _ _ hWittVectorEqMul
    have hWittVectorEqBy_6 : β * wittVector ∈ L.lattice := by
      have e : β * wittVector = β * (wittVector - ((j * i : ℤ) : ℂ) * w) + ((j * i : ℤ) : ℂ) * (β * w) := by ring
      rw [e]
      exact add_mem (hMulMemLattice_3 _ hPowEqPowPos_15) (mulMemLattice_12 L _ hLogBound_62)
    have hWittVectorEqBy_8 : (N : ℂ) * wittVector ∈ L.lattice := by
      rw [← hkerImpl_2, latticeIff_4 (σ l) L hArrIdentityIdentity N wittVector, hu3, ← map_nsmul, ← latticeIff_4 l L hPolynomialIdentity_6 N u,
        (hkerImpl _).2 hNu, map_zero]
    have hWittVectorIdentity_21 : (a : ℂ) * wittVector ∈ L.lattice := by rw [← hNa]; exact hWittVectorEqBy_8
    obtain ⟨mvPolynomialInProof, hk0Impl⟩ := mulMemLattice_4 τ hτ s hs a b c ha hp hq wittVector hWittVectorIdentity_21 hWittVectorEqBy_6
    have hinj : ∀ t : ℤ, (t : ℂ) * wittVector ∈ L.lattice → (t : ℂ) * u ∈ L.lattice := by
      intro t ht
      rw [← hkerImpl]
      apply injectiveInProof_78 σ l
      rw [map_zero, mulIdentity_259 l L hPolynomialIdentity_6 t u, map_zsmul, ← hu3, ← mulIdentity_259 (σ l) L hArrIdentityIdentity,
        (hkerImpl_2 _).2 ht]
    have hordImpl : ∀ t : ℤ, (t : ℂ) * u ∈ L.lattice → a ∣ t := fun t ht => aDvdT τ hτ s hs a ha t ht
    obtain ⟨x0, hx0⟩ := wittVectorMemLattice L u wittVector a mvPolynomialInProof ha hk0Impl hau hinj hordImpl
    obtain ⟨M'', latticeConditionM⟩ := IsogenyEstimates.TranscendenceMethod.ZmultiplesAddOrderOfTheory.latticeIff_3 L wittVector N inlInr hWittVectorEqBy_8
    obtain ⟨e2, e3Impl⟩ := powBoundInlInr σ l L L hPolynomialIdentity_6 hArrIdentityIdentity u N inlInr hNu M hM wittVector hu3 M'' latticeConditionM
    have submoduleSpanInProof_52 := mEqLattice L M M'' u wittVector hM latticeConditionM mvPolynomialInProof x0 hk0Impl hx0
    obtain ⟨f2, f3Impl⟩ := leAntisymmLogEq M'' M submoduleSpanInProof_52
    have h2' : σ M.g₂ = M.g₂ := by rw [← e2, f2]
    have h3Impl : σ M.g₃ = M.g₃ := by rw [← e3Impl, f3Impl]
    unfold JInvariantUnlikelyIntersections.P.germInProof
    simp [map_div₀, h2', h3Impl, map_ofNat]
  have hJLeM : JInvariantUnlikelyIntersections.P.germInProof M = upperHalfPlaneOfComplex ((a : ℂ) * τ) := by
    have hsa : s / a ≠ 0 := div_ne_zero hs ha0
    set M0 := periodPair_19 (LtImpl β hHBound_2) (s / a) hsa with hM0Impl
    have hLatticeIdentity_6 : M.lattice = M0.lattice := by
      ext z
      rw [hM z, periodPairIffLattice_2, latticeIffAdd_5]
      constructor
      · rintro ⟨k, hk⟩
        rw [periodPairIffLattice_2, latticeIffAdd_5] at hk
        obtain ⟨m, n, e⟩ := hk
        refine ⟨k + a * m, n, ?_⟩
        have hss : s⁻¹ * s = 1 := inv_mul_cancel₀ hs
        have haaImpl : (a : ℂ) * (a : ℂ)⁻¹ = 1 := mul_inv_cancel₀ ha0
        rw [hu, div_eq_mul_inv] at e
        rw [inv_div, div_eq_mul_inv, hβ]
        push_cast
        linear_combination (a : ℂ) * e + (-(k : ℂ) * ((a : ℂ) * (a : ℂ)⁻¹)) * hss + (-(k : ℂ)) * haaImpl
      · rintro ⟨m, n, e⟩
        refine ⟨m, ?_⟩
        rw [periodPairIffLattice_2, latticeIffAdd_5]
        refine ⟨0, n, ?_⟩
        have hss : s⁻¹ * s = 1 := inv_mul_cancel₀ hs
        have haaImpl : (a : ℂ) * (a : ℂ)⁻¹ = 1 := mul_inv_cancel₀ ha0
        rw [inv_div, div_eq_mul_inv, hβ] at e
        rw [hu, div_eq_mul_inv]
        push_cast
        linear_combination (a : ℂ)⁻¹ * e + ((m : ℂ) * (a : ℂ)⁻¹) * hss + (s⁻¹ * z - (n : ℂ) * τ) * haaImpl
    have logHeightLeNum : M0.ω₂ / M0.ω₁ = (a : ℂ) * τ := by
      show s / a * β / (s / a * 1) = (a : ℂ) * τ
      rw [hβ]
      field_simp
    obtain ⟨f2, f3Impl⟩ := leAntisymmLogEq M M0 hLatticeIdentity_6
    have : JInvariantUnlikelyIntersections.P.germInProof M = JInvariantUnlikelyIntersections.P.germInProof M0 := by
      unfold JInvariantUnlikelyIntersections.P.germInProof
      rw [f2, f3Impl]
    rw [this, hJ1 M0 (by rw [logHeightLeNum]; exact hHBound_2), logHeightLeNum]
  have hIsAlgebraicEqBy_14 : IsAlgebraic ℚ l := by
    have h1 : IsAlgebraic ℚ (⟨l, hLFDistinct⟩ : hcoordEach) := Algebra.IsAlgebraic.isAlgebraic _
    exact (IntermediateField.isAlgebraic_iff).mp h1
  obtain ⟨mvPolynomialGtInl, hInlInr_12⟩ := filterUpwardsEventuallyGeAtTop_2 l L hIsAlgebraicEqBy_14 hPolynomialIdentity_6 u N inlInr hNu M hM
  have hAlgebraMapIdentity_69 : IsAlgebraic ℚ (JInvariantUnlikelyIntersections.P.germInProof M) := by
    rw [← mem_algebraicClosure_iff] at mvPolynomialGtInl hInlInr_12 ⊢
    unfold JInvariantUnlikelyIntersections.P.germInProof
    refine div_mem (mul_mem ?_ (pow_mem mvPolynomialGtInl 3)) (sub_mem (pow_mem mvPolynomialGtInl 3) (mul_mem ?_ (pow_mem hInlInr_12 2)))
    · have := natCast_mem (algebraicClosure ℚ ℂ) 1728
      simp
    · have := natCast_mem (algebraicClosure ℚ ℂ) 27
      simp
  have hIsAlgebraicEqTowerTop : IsAlgebraic NumberFieldLamCondition (JInvariantUnlikelyIntersections.P.germInProof M) := hAlgebraMapIdentity_69.tower_top NumberFieldLamCondition
  obtain ⟨y, hy⟩ := JInvariantUnlikelyIntersections.C.arootsInProof.2 NumberFieldLamCondition (JInvariantUnlikelyIntersections.P.germInProof M) hIsAlgebraicEqTowerTop
    (fun σ' => hfix σ'.toRingHom (fun z hz => σ'.commutes ⟨z, hz⟩))
  refine ⟨NumberFieldLamCondition, le_trans hHcoordEachAlgebraMap hFactorialBoundIdentity, hMap_2, by omega, ?_, r, hHcoordEach_3, hr2Impl⟩
  rw [← hJLeM, ← hy]
  exact y.2

end

end JInvariantUnlikelyIntersections.G.MaxSynthPendingDepthMemZmultiplesTheory

namespace JInvariantUnlikelyIntersections.G

theorem mInProof : IntermediateFieldFiniteDimensional_12 := MaxSynthPendingDepthMemZmultiplesTheory.hcoordEachLinearCombination

end JInvariantUnlikelyIntersections.G
