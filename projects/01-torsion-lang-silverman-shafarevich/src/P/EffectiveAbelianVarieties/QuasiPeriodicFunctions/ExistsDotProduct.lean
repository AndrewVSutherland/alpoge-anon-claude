import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.SubIffIdeal
import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.AlgebraicNumbers3
import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.AddMem

namespace ChartsAndUniformization.PadicAlgClRingAutTheory

open Complex ThetaCharacteristics ThetaCharacteristics.K AlgebraicNumberSetting Polynomial Matrix

theorem metricStrictBound {q : ℕ} [Fact q.Prime] (ε : AlgebraicNumbers →+* PadicAlgCl q) (K : snocLast) [NumberField K] :
    ∃ ρ : ℝ, 1 < ρ ∧ ∀ w : K, w ≠ 0 → ∃ z : ℤ, ‖ε w‖ = ρ ^ z := by
  let j : K →+* PadicAlgCl q := ε.comp (algebraMap K AlgebraicNumbers)
  obtain ⟨π, hπ⟩ := (PadicAlgClNormedFieldTheory.isPrimeIffEval j).valuation_exists_uniformizer K
  refine ⟨‖j π⁻¹‖, not_le.1 fun k => ?_, fun w hw =>
    ⟨WithZero.log ((PadicAlgClNormedFieldTheory.isPrimeIffEval j).valuation K w), ?_⟩⟩
  · rw [← PadicAlgClNormedFieldTheory.valuationIffNorm_2, map_inv₀, hπ, ← WithZero.exp_neg, ← WithZero.exp_zero,
      WithZero.exp_le_exp] at k
    omega
  · rw [map_inv₀, norm_inv, _root_.inv_zpow']
    exact PadicAlgClNormedFieldTheory.normEqLog_2 j hπ hw

section
variable {n : Type}

theorem isIntegralIff_2 {a : ZmultiplesCarrier n} : a ∈ submoduleInProof_19 n ↔ ∃ l : (n → ℤ) × (n → ℤ),
    a = (fun i => (l.1 i : ℚ), fun i => (l.2 i : ℚ)) := by
  constructor
  · rintro ⟨h₁, h₂⟩
    choose x hx using fun i => AddSubgroup.mem_zmultiples_iff.1 (h₁ i trivial)
    choose y hy using fun i => AddSubgroup.mem_zmultiples_iff.1 (h₂ i trivial)
    exact ⟨(x, y), Prod.ext (funext fun i => by simp [← hx]) (funext fun i => by simp [← hy])⟩
  · rintro ⟨l, rfl⟩
    exact ⟨fun i _ => ⟨l.1 i, by simp⟩, fun i _ => ⟨l.2 i, by simp⟩⟩

theorem injectiveInProof_20 : Function.Injective (ChartsAndUniformization.existsEncArr : ZmultiplesCarrier n → V n) := fun a b h =>
  Prod.ext (funext fun i => Rat.cast_injective (α := ℝ) (congrFun (congrArg Prod.fst h) i))
    (funext fun i => Rat.cast_injective (α := ℝ) (congrFun (congrArg Prod.snd h) i))

theorem submoduleIff_7 {a : ZmultiplesCarrier n} : a ∈ submoduleInProof_19 n ↔ ∃ l, ChartsAndUniformization.existsEncArr a = weierstrassPIdentity l :=
  isIntegralIff_2.trans (exists_congr fun l => by
    rw [← injectiveInProof_20.eq_iff]
    exact Eq.congr_right (by ext <;> simp [ChartsAndUniformization.existsEncArr, weierstrassPIdentity]))

theorem xIdentity_7 {x : V n} (h : IsRat x) : ∃ a, ChartsAndUniformization.existsEncArr a = x := by
  obtain ⟨m, l, m0, h⟩ := h
  have m0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 m0
  refine ⟨(fun i => l.1 i / m, fun i => l.2 i / m), Prod.ext (funext fun i => ?_)
    (funext fun i => ?_)⟩
  · have : (m : ℝ) * x.1 i = l.1 i := congrFun (congrArg Prod.fst h) i
    simp [ChartsAndUniformization.existsEncArr, ← this, m0]
  · have : (m : ℝ) * x.2 i = l.2 i := congrFun (congrArg Prod.snd h) i
    simp [ChartsAndUniformization.existsEncArr, ← this, m0]

variable [Fintype n]

theorem finitePlaceEqAlgebraMap (a : ZmultiplesCarrier n) : ∃ m : ℕ, m ≠ 0 ∧ m • a ∈ submoduleInProof_19 n := by
  classical
  have key : ∀ (x : ℚ) (m : ℕ), x.den ∣ m → m • x ∈ AddSubgroup.zmultiples (1 : ℚ) := by
    rintro x _ ⟨c, rfl⟩
    refine ⟨c * x.num, ?_⟩
    simp only [zsmul_eq_mul, nsmul_eq_mul, mul_one]
    push_cast
    rw [← Rat.mul_den_eq_num]
    ring
  refine ⟨(∏ i, (a.1 i).den) * ∏ i, (a.2 i).den, by positivity, fun i _ => key _ _ ?_,
    fun i _ => key _ _ ?_⟩
  · exact (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_right _
  · exact (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_left _

theorem existsDotProduct {a b : ZmultiplesCarrier n} (ha : a ∈ submoduleInProof_19 n) (hb : b ∈ submoduleInProof_19 n) :
    ∃ s t : ℤ, subIsSymm a b = s ∧ b.1 ⬝ᵥ b.2 = t := by
  obtain ⟨x, rfl⟩ := isIntegralIff_2.1 ha
  obtain ⟨y, rfl⟩ := isIntegralIff_2.1 hb
  exact ⟨x.1 ⬝ᵥ y.2 - x.2 ⬝ᵥ y.1, y.1 ⬝ᵥ y.2, by simp [subIsSymm, dotProduct], by simp [dotProduct]⟩

end

variable {σ : RingAut ℂ} {M : ℕ}
end ChartsAndUniformization.PadicAlgClRingAutTheory
