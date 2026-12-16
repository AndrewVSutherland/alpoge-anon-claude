import P.AbcPolynomialMethod.AuxiliaryBinaryForms.Chart

open MvPolynomial ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials

namespace Arithmetic.ChartVanishingPolynomial

variable {p : ℕ} {K : Type} [Field K] {m : ℕ}

private theorem finsuppIdentity_135 {σ : Type} (s : ℤ) (w : σ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => s * (w v : ℤ)) a = s * Finsupp.weight w a := by
  simp [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, mul_left_comm]

private theorem finsuppEqSuccPos_2 (b : ProjectiveVarietiesCondition (depInProof 2 (m + 1))) :
    Finsupp.weight (fun v : elimInr (depInProof 2 (m + 1)) => if v.1 = (0, 0) then 1 else 0) b =
      b ⟨(0, 0), Nat.succ_pos m⟩ := by
  rw [Finsupp.weight_apply, Finsupp.sum, Finset.sum_eq_single ⟨(0, 0), Nat.succ_pos m⟩]
  · simp
  · intro v _ hvImpl
    rw [ite_eq_right_iff.2 fun h => absurd (Subtype.ext h) hvImpl]
    simp
  · intro h
    simp [Finsupp.notMem_support_iff.1 h]

private theorem finsuppBound_25 {u ω : elimInr (depInProof 2 (m + 1)) → ℤ}
    {z : Pt p (Fin 2) (idealMvPowerSeries K (depInProof 2 (m + 1)))}
    (hz : ∀ v : elimInr (depInProof 2 (m + 1)), (z v.1.1).coeff v.1.2 ∈ (WittVectorDegrees.mvPolynomialInProof_14 K u).F (ω v))
    (a : ProjectiveVarietiesCondition (depInProof 2 (m + 1))) :
    ∀ b ∈ (ev K _ z (monomial a 1)).support, Finsupp.weight u b ≤ Finsupp.weight ω a := by
  refine WittVectorDegrees.mvPolynomialIffSupport.1 (WittVectorDegrees.MulCompatibleAddSubgroups.mvPolynomialEqAlgebraMap_2 _ (fun r => ?_) ω _ _ _ (fun v _ => hz v) fun b hb => ?_)
  · rw [algebraMap_eq]; exact WittVectorDegrees.mvPolynomialMembership u r
  · rw [Finset.mem_singleton.1 (support_monomial_subset hb)]

private theorem aevalIdentityEqSuccPos_4 :
    (aevalIdentity p (depInProof 2 (m + 1)) K 0).coeff 0 = (X ⟨(0, 0), Nat.succ_pos m⟩ : idealMvPowerSeries K (depInProof 2 (m + 1))) := by
  simp [aevalIdentity]

private theorem wittVectorMembership_7 {u : elimInr (depInProof 2 (m + 1)) → ℤ} {c : ℕ → ℤ} (h₀ : 0 ≤ c 0)
    (h : ∀ j (hj : j < m + 1), 0 < j → u ⟨(0, j), hj⟩ ≤ c j) (j : ℕ) :
    (WittVectorDegrees.wittVector_7 p (aevalIdentity p (depInProof 2 (m + 1)) K 0).coeff).coeff j ∈ (WittVectorDegrees.mvPolynomialInProof_14 K u).F (c j) := by
  simp only [WittVectorDegrees.wittVector_7, aevalIdentity, WittVector.coeff_mk]
  split_ifs with h₁ h₂
  · subst h₁; exact WittVectorDegrees.monotoneMvPolynomial u h₀ (WittVectorDegrees.mvPolynomialInProof_14 K u).one
  · exact WittVectorDegrees.monotoneMvPolynomial u (h j h₂ (Nat.pos_of_ne_zero h₁)) (WittVectorDegrees.mvPolynomialMembership_2 u _)
  · exact zero_mem _

private theorem aevalIdentityMembership_14 {u : elimInr (depInProof 2 (m + 1)) → ℤ} {c : ℕ → ℤ}
    (h : ∀ j (hj : j < m + 1), u ⟨(1, j), hj⟩ ≤ c j) (j : ℕ) :
    (aevalIdentity p (depInProof 2 (m + 1)) K 1).coeff j ∈ (WittVectorDegrees.mvPolynomialInProof_14 K u).F (c j) := by
  simp only [aevalIdentity, WittVector.coeff_mk]
  split_ifs with h₁
  · exact WittVectorDegrees.monotoneMvPolynomial u (h j h₁) (WittVectorDegrees.mvPolynomialMembership_2 u _)
  · exact zero_mem _

private theorem finsuppBound_15 [Fact p.Prime] (e : ℕ) {u ω : elimInr (depInProof 2 (m + 1)) → ℤ}
    (h₀ : ∀ j (hj : j < m + 1),
      (WittVector.teichmuller p (X ⟨(0, 0), Nat.succ_pos m⟩ : idealMvPowerSeries K (depInProof 2 (m + 1))) *
        WittVectorDegrees.wittVector_7 p (aevalIdentity p (depInProof 2 (m + 1)) K 0).coeff ^ e).coeff j ∈
        (WittVectorDegrees.mvPolynomialInProof_14 K u).F (ω ⟨(0, j), hj⟩))
    (h₁ : ∀ j (hj : j < m + 1),
      (aevalIdentity p (depInProof 2 (m + 1)) K 1).coeff j ∈ (WittVectorDegrees.mvPolynomialInProof_14 K u).F (ω ⟨(1, j), hj⟩))
    (a : ProjectiveVarietiesCondition (depInProof 2 (m + 1))) :
    ∀ b ∈ (chartImpl p K m e (monomial a 1)).support, Finsupp.weight u b ≤ Finsupp.weight ω a := by
  rw [chartImpl, aevalIdentityEqSuccPos_4]
  refine finsuppBound_25 (fun v => ?_) a
  obtain ⟨⟨l, j⟩, hj⟩ := v
  fin_cases l
  · exact h₀ j hj
  · exact h₁ j hj

private theorem succPosLeMul [Fact p.Prime] [CharP K p] (s : ℤ) (e : ℕ)
    (a : ProjectiveVarietiesCondition (depInProof 2 (m + 1))) :
    ∀ b ∈ (chartImpl p K m e (monomial a 1)).support,
      s * b ⟨(0, 0), Nat.succ_pos m⟩ ≤ s * mapDomainEqDegree p a 0 := by
  intro b hb
  let u : elimInr (depInProof 2 (m + 1)) → ℤ := fun v => s * ((if v.1 = (0, 0) then 1 else 0 : ℕ) : ℤ)
  have hW : WittVectorDegrees.AnalyticAtCondition (WittVectorDegrees.mvPolynomialInProof_14 K u) 0 m (WittVectorDegrees.wittVector_7 p (aevalIdentity p (depInProof 2 (m + 1)) K 0).coeff) :=
    fun j _ =>
      wittVectorMembership_7 (m := m) (c := fun j => 0 * (p : ℤ) ^ j) (by simp)
        (fun j hj hMulLeAdd => by simp [u, hMulLeAdd.ne']) j
  have hz := (WittVectorDegrees.AnalyticAtCondition.lamWittVector (m := m) (p := p)
    (WittVectorDegrees.mvPolynomialMembership_2 (R := K) u ⟨(0, 0), Nat.succ_pos m⟩)).mul
    (hW.pow e)
  have := finsuppBound_15 (u := u)
    (ω := fun v => s * ((if v.1.1 = 0 then p ^ v.1.2 else 0 : ℕ) : ℤ)) e
    (fun j hj => by simpa [u] using hz j (Nat.lt_succ_iff.mp hj))
    (fun j hj => by
      simpa [u] using
        aevalIdentityMembership_14 (m := m) (u := u) (c := fun _ => 0) (fun j hj => by simp [u]) j)
    a b hb
  rwa [finsuppIdentity_135, finsuppIdentity_135, finsuppEqSuccPos_2] at this

private theorem mulBoundInProof_466 [Fact p.Prime] [CharP K p] (s : ℤ) (e : ℕ)
    (a : ProjectiveVarietiesCondition (depInProof 2 (m + 1))) :
    ∀ b ∈ (chartImpl p K m e (monomial a 1)).support, s * mapDomainEqDegree p b 1 ≤ s * mapDomainEqDegree p a 1 := by
  intro b hb
  let u : elimInr (depInProof 2 (m + 1)) → ℤ := fun v => s * ((if v.1.1 = 1 then p ^ v.1.2 else 0 : ℕ) : ℤ)
  have hW : WittVectorDegrees.AnalyticAtCondition (WittVectorDegrees.mvPolynomialInProof_14 K u) 0 m (WittVectorDegrees.wittVector_7 p (aevalIdentity p (depInProof 2 (m + 1)) K 0).coeff) :=
    fun j _ =>
      wittVectorMembership_7 (m := m) (c := fun j => 0 * (p : ℤ) ^ j) (by simp)
        (fun j hj _ => by simp [u]) j
  have hz := (WittVectorDegrees.AnalyticAtCondition.lamWittVector (m := m) (p := p)
    (WittVectorDegrees.mvPolynomialMembership_2 (R := K) u ⟨(0, 0), Nat.succ_pos m⟩)).mul
    (hW.pow e)
  have := finsuppBound_15 (u := u) (ω := u) e
    (fun j hj => by simpa [u] using hz j (Nat.lt_succ_iff.mp hj))
    (fun j hj => by
      simpa [u] using aevalIdentityMembership_14 (m := m) (u := u) (c := fun j => s * (p : ℤ) ^ j)
        (fun j hj => by simp [u]) j) a b hb
  rwa [finsuppIdentity_135, finsuppIdentity_135] at this

private theorem mulBoundInProof_431 [Fact p.Prime] [CharP K p] (a : ProjectiveVarietiesCondition (depInProof 2 (m + 1))) :
    ∀ b ∈ (chartImpl p K m 1 (monomial a 1)).support, mapDomainEqDegree p b 0 ≤ 2 * mapDomainEqDegree p a 0 := by
  intro b hb
  let u : elimInr (depInProof 2 (m + 1)) → ℤ := fun v => 1 * ((if v.1.1 = 0 then p ^ v.1.2 else 0 : ℕ) : ℤ)
  have hW : WittVectorDegrees.AnalyticAtCondition (WittVectorDegrees.mvPolynomialInProof_14 K u) 1 m (WittVectorDegrees.wittVector_7 p (aevalIdentity p (depInProof 2 (m + 1)) K 0).coeff) :=
    fun j _ =>
      wittVectorMembership_7 (m := m) (c := fun j => 1 * (p : ℤ) ^ j) (by simp)
        (fun j hj _ => by simp [u]) j
  have hz := (WittVectorDegrees.AnalyticAtCondition.lamWittVector (m := m) (p := p)
    (WittVectorDegrees.mvPolynomialMembership_2 (R := K) u ⟨(0, 0), Nat.succ_pos m⟩)).mul
    (hW.pow 1)
  have := finsuppBound_15 (u := u)
    (ω := fun v => 2 * ((if v.1.1 = 0 then p ^ v.1.2 else 0 : ℕ) : ℤ)) 1
    (fun j hj => by
      convert hz j (Nat.lt_succ_iff.mp hj) using 2
      simp [u])
    (fun j hj => by
      simpa [u] using
        aevalIdentityMembership_14 (m := m) (u := u) (c := fun _ => 0) (fun j hj => by simp [u]) j)
    a b hb
  rw [finsuppIdentity_135, finsuppIdentity_135, one_mul] at this
  unfold mapDomainEqDegree
  exact_mod_cast this

private theorem chartMonomial_2 [Fact p.Prime] [CharP K p] (e : ℕ) (a : ProjectiveVarietiesCondition (depInProof 2 (m + 1))) :
    ∀ b ∈ (chartImpl p K m e (monomial a 1)).support, finsuppWeight_5 p m b ≤ finsuppWeight_5 p m a := by
  intro b hb
  let u : elimInr (depInProof 2 (m + 1)) → ℤ := fun v => ((v.1.2 * p ^ v.1.2 : ℕ) : ℤ)
  have hm := WittVectorDegrees.monotoneMvPolynomial (R := K) u
  have hW : WittVectorDegrees.CoeffCondition_3 (WittVectorDegrees.mvPolynomialInProof_14 K u) 0 m (WittVectorDegrees.wittVector_7 p (aevalIdentity p (depInProof 2 (m + 1)) K 0).coeff) :=
    fun j _ =>
      wittVectorMembership_7 (m := m) (c := fun j => (0 + j) * (p : ℤ) ^ j) (by simp)
        (fun j hj _ => by simp [u]) j
  have hT : WittVectorDegrees.CoeffCondition_3 (WittVectorDegrees.mvPolynomialInProof_14 K u) 0 m
      (WittVector.teichmuller p (X ⟨(0, 0), Nat.succ_pos m⟩ : idealMvPowerSeries K (depInProof 2 (m + 1)))) :=
    WittVectorDegrees.AnalyticAtCondition.toR hm
      (WittVectorDegrees.AnalyticAtCondition.lamWittVector (by simpa [u] using WittVectorDegrees.mvPolynomialMembership_2 (R := K) u ⟨(0, 0), Nat.succ_pos m⟩))
  have hz := WittVectorDegrees.CoeffCondition_3.mul hm hT (WittVectorDegrees.CoeffCondition_3.pow hm hW e)
  have := finsuppBound_15 (u := u) (ω := u) e
    (fun j hj => by simpa [u] using hz j (Nat.lt_succ_iff.mp hj))
    (fun j hj => aevalIdentityMembership_14 (m := m) (u := u) (c := fun j => ((j * p ^ j : ℕ) : ℤ))
      (fun j hj => le_rfl) j) a b hb
  rw [WittVectorDegrees.finsuppIdentity_2, WittVectorDegrees.finsuppIdentity_2] at this
  exact_mod_cast this

theorem chartMonomialMulBound : PrimeCharPCondition_97 := by
  intro p _ K _ _ m e a
  refine ⟨fun b hb => ⟨?_, ?_, chartMonomial_2 e a b hb⟩, fun b hb => ?_⟩
  · have h₁ := succPosLeMul 1 e a b hb
    have h₂ := succPosLeMul (-1) e a b hb
    omega
  · have h₁ := mulBoundInProof_466 1 e a b hb
    have h₂ := mulBoundInProof_466 (-1) e a b hb
    omega
  · have h₁ := succPosLeMul 1 1 a b hb
    have h₂ := succPosLeMul (-1) 1 a b hb
    have h₃ := mulBoundInProof_431 a b hb
    omega

end Arithmetic.ChartVanishingPolynomial
