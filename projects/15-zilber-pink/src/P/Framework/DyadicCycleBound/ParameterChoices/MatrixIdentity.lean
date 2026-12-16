module
public import P.Framework.DyadicCycleBound.ParameterChoices.TacticIdent

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open LogImpl

private theorem genEqAlgebraMap (c : ℕ) : ∃ ν, 10000 ≤ ν ∧ c * ν ≤ 2 ^ ν := by
  obtain ⟨b₀, hb⟩ := @powGe Val.aevalEqZero_2 c 1
  refine ⟨b₀ + 10000, by omega, ?_⟩
  have h := hb (b₀ + 10000) (by omega)
  rw [pow_one] at h
  exact le_trans (Nat.le_add_right _ 2) h

private def leAddRight_2 (a : ℕ) : ℕ := 464 + 2 * (12 * (a * 466) + 11)
private def leAddRight (a : ℕ) : ℕ := a * leAddRight_2 a + 1021 * (a * leAddRight_2 a + leAddRight_2 a) + 1

private def matrixInProof_659 (k : FrameElimCondition) (g : TacticDataInProof) (I₁ I₂ l l₂ T₂ T' : ℕ) : PowBoundAddBoundLamSqLeData :=
  let T := T' + (l + 1)
  { T', l, T₂, l₂, I₁, I₂
    H := 2 ^ (10 * g.ζ) - 1, b := 10 * g.ζ, π := 2 ^ g.p, q := 2 ^ (22 * g.ζ)
    ratFuncSubmodule := 2 ^ g.R, SubmoduleMatrixCondition := 2 ^ g.R, matrixInProof_10 := 2 ^ g.R, k₀ := 2 ^ (g.A₁ + g.Γ + g.p + g.ζ), W₀ := 2 ^ g.w₀
    y := 2 ^ (g.Γ + g.Ω), Co := 2 ^ (2 * g.A₁ + 2 * g.ζ), MatrixSubmoduleMvPolynomialCondition := 2 ^ (4 * g.A₁ + 3 * g.ζ)
    no := 2 ^ (12 * g.A₁ + 10 * g.ζ), γ₁ := 2 ^ g.Γ, mvPolynomialInProof_119 := g.ζ, σ₁ := 2 ^ g.s₁, q₁ := g.μ
    Ci := 2 ^ (3 * g.A₂ + 2 * I₂ + 3 * g.ζ), logCondition_4 := 2 ^ (6 * g.A₂ + 4 * I₂ + 5 * g.ζ)
    subringInProof_24 := 2 ^ (18 * g.A₂ + 12 * I₂ + 16 * g.ζ), γ₂ := 2 ^ I₂
    hAddIdentity := 4 * (0 + k.K * 2 ^ (12 * g.A₁ + 10 * g.ζ)) + g.ζ
    σ₂ := 2 ^ g.s₂, σ₃ := 2 ^ (2 * g.A₁ + g.Γ + 2 * (l + 1) + I₂ + g.ζ)
    D₁ := 2 ^ (25 * (g.A₂ + I₂)), D := 2 ^ (2 * l₂), d := 2 * l₂, valuePos_26 := Nat.two_pow_pos _
    s := 2 ^ (g.Ω + T + 11 * g.ζ), Δ := 2 ^ (g.Ω + T), h₀ := 2 ^ (g.Ω + 22 * g.ζ)
    h := 2 ^ (g.Ω + 22 * g.ζ) * 2 ^ T + 1
    logCondition_3 := 2 ^ (g.Ω + T + g.A₁ + g.Γ + g.ζ), logCondition_2 := 2 ^ (g.Ω + T + g.A₂ + I₂ + 2 * g.ζ)
    logCondition_6 := 2 ^ (2 * g.A₁ + 2 * (l + 1) + I₂ + 2 * g.ζ), logCondition_5 := 2 ^ (2 * g.A₁ + 2 * (l + 1) + 2 * I₂ + g.A₂ + 2 * g.ζ)
    Λ := T₂ + l₂ + g.A₁ + (l + 1) + g.A₂ + I₂ + 2 * g.ζ
    submoduleInProof_29 := 2 ^ g.wbImpl, x₂ := 2 ^ (g.w₀ + 5 * g.τ + g.ζ), kkImpl := 2 ^ g.τ, W₃ := 2 ^ g.w₃
    v₀ := 2 ^ g.Ω, v := 2 ^ (g.Ω + 5 * g.ζ), lam := 2 ^ g.ζ, z := 2 ^ g.ζ, kt := 2 ^ (74 * g.ζ)
    C₀ := 2 ^ (23 * g.ζ), C₀' := 2 ^ (24 * g.ζ), n := 2 ^ (73 * g.ζ), pointSubmodule := 2 ^ (g.p + 1032 * g.τ)
    c₁ := 2 ^ (g.Ω + T + 23 * g.ζ), c := 2 ^ (g.Ω + T + g.Γ + 13 * g.ζ), c₂ := 2 ^ (g.Ω + T + g.Γ + 14 * g.ζ)
    g := 2 ^ (g.Ω + T + 11 * g.ζ), m₁ := 2 ^ (g.Ω + T + g.Γ + 2 * g.ζ), m₃ := 2 ^ (g.Ω + T + 9 * g.ζ)
    bbImpl := 2 ^ (74 * g.ζ), w := 3 * T, modularFormEta := 2 ^ (g.Ω + 167 * g.ζ) }

private theorem subAddCancelOneLeTwoPow (k : FrameElimCondition) {g : TacticDataInProof} (hμ : mvPolynomialInProof_6 g.μ g.ν) (I₁ I₂ l l₂ T₂ T' : ℕ) :
    submoduleInProof_12 (matrixInProof_659 k g I₁ I₂ l l₂ T₂ T') g := by
  constructor
  all_goals first | exact hμ | exact Nat.sub_add_cancel Nat.one_le_two_pow | rfl

theorem matrixIdentity_54 (k : FrameElimCondition) (h1 : 1 ≤ k.a) (h3 : 1 ≤ k.K) : ∃ e', 8 ≤ e' ∧ ∀ k4 : PreData, k4.e' = e' →
    ∃ P g, Choice k k4 P g := by
  refine ⟨2 * leAddRight k.a + 8, by omega, fun k4 he => ?_⟩
  obtain ⟨S, hS⟩ : ∃ S, S = 1000 + k.a + k.e + k.K + k.n₀ + k.cp + k4.x + k4.C + k4.C₂ + k4.C₃ + k4.n₀ + k4.β +
    k4.K := ⟨_, rfl⟩
  obtain ⟨ν, hν, hc⟩ := genEqAlgebraMap ((10400 + 20 * k4.C₂ + 2 * k4.C₃) * leAddRight k.a * (10000 + k4.C₃) + S)
  obtain ⟨ζ, hζ⟩ : ∃ ζ, ζ = (10000 + k4.C₃) * ν := ⟨_, rfl⟩
  have hMulEqMulLeMulRight_2 : 10000 * ν ≤ ζ := hζ ▸ Nat.mul_le_mul_right ν (by omega)
  have hMulEqMulLeMulRight : k4.C₃ * ν ≤ ζ := hζ ▸ Nat.mul_le_mul_right ν (by omega)
  obtain ⟨Γ, hΓ⟩ : ∃ Γ, Γ = 464 * ζ := ⟨_, rfl⟩
  obtain ⟨A₁, hA₁⟩ : ∃ A₁, k.a * (Γ + 2 * ζ) = A₁ := ⟨_, rfl⟩
  obtain ⟨α₀, hα₀⟩ : ∃ α₀, α₀ = 12 * A₁ + 11 * ζ := ⟨_, rfl⟩
  obtain ⟨I₂, hI₂⟩ : ∃ I₂, I₂ = Γ + 2 * α₀ := ⟨_, rfl⟩
  obtain ⟨A₂, hA₂⟩ : ∃ A₂, k.a * I₂ = A₂ := ⟨_, rfl⟩
  obtain ⟨l₂, hl₂⟩ : ∃ l₂, l₂ = 1021 * (A₂ + I₂) := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = A₂ + l₂ + ζ := ⟨_, rfl⟩
  have hCardLeG_2 : τ = leAddRight k.a * ζ := by subst_vars; unfold leAddRight leAddRight_2; ring
  obtain ⟨l, hl⟩ : ∃ l, l = 1040 * τ + k4.C₂ * (2 * τ) := ⟨_, rfl⟩
  obtain ⟨μ, hSingleEqFinsupp⟩ : ∃ μ, μ = 10 * l + S + k4.C₃ * (2 * τ) := ⟨_, rfl⟩
  have hAddEqAddMem : Γ + 2 * ζ ≤ A₁ := hA₁ ▸ Nat.le_mul_of_pos_left _ h1
  have hExpIdentity_9 : I₂ ≤ A₂ := hA₂ ▸ Nat.le_mul_of_pos_left _ h1
  have hμ : mvPolynomialInProof_6 μ ν := by
    have e : μ = (10400 + 20 * k4.C₂ + 2 * k4.C₃) * leAddRight k.a * (10000 + k4.C₃) * ν + S := by
      rw [hSingleEqFinsupp, hl, hCardLeG_2, hζ]; ring
    have hS' : S ≤ S * ν := Nat.le_mul_of_pos_right _ (by omega)
    unfold mvPolynomialInProof_6
    rw [add_mul] at hc
    omega
  have zeroLeCardDistinct : 100 * μ ≤ 2 ^ (74 * ζ) :=
    xLeY (mvPolynomialInProof_6.mul (mvPolynomialInProof_6.mvPolynomialOfNat 100) hμ) (idealMvPolynomial_2.powLeExp_3 _) (by show 100 + ν ≤ 74 * ζ; omega)
  have hkkImpl : 100 * 2 ^ (74 * ζ) ≤ 2 ^ τ :=
    xLeY (mvPolynomialInProof_6.mul (mvPolynomialInProof_6.mvPolynomialOfNat 100) (mvPolynomialInProof_6.powLeExp_3 _)) (idealMvPolynomial_2.powLeExp_3 _) (by show 100 + 74 * ζ ≤ τ; omega)
  obtain ⟨wbImpl, hwb⟩ : ∃ wbImpl, wbImpl = 10 * 2 ^ τ - (A₂ + I₂ + (A₁ + I₂ + A₂ + (l + 1)) + l₂ + A₁ + (l + 1)) :=
    ⟨_, rfl⟩
  obtain ⟨w₀, hw₀⟩ : ∃ w₀, w₀ = wbImpl + A₂ + I₂ := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, p = w₀ + (A₁ + I₂ + A₂ + (l + 1)) + l₂ + A₁ := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = w₀ + (A₁ + (463 * ζ + 2 * α₀) + A₂ + (l + 1)) + l₂ + A₁ := ⟨_, rfl⟩
  obtain ⟨Ω, mvPowerSeriesPderiv⟩ : ∃ Ω, Ω = p + (l + 1) := ⟨_, rfl⟩
  obtain ⟨s₁, hs₁⟩ : ∃ s₁, s₁ = Γ + p + (Ω + Γ + ζ + (l + 1)) := ⟨_, rfl⟩
  obtain ⟨s₂, hs₂⟩ : ∃ s₂, s₂ = wbImpl + 2 * A₁ + I₂ + 2 * (l + 1) + (Ω + Γ + A₁ + ζ + (l + 1)) + Γ := ⟨_, rfl⟩
  obtain ⟨w₃, hw₃⟩ : ∃ w₃, w₃ = Ω + 4 * ζ - τ - 2 * 2 ^ τ := ⟨_, rfl⟩
  have hMulStrictBound_3 : Ω = 10 * 2 ^ τ := by
    clear * - hwb hw₀ hp mvPowerSeriesPderiv zeroLeCardDistinct hkkImpl hSingleEqFinsupp hl hτ hl₂ hI₂ hα₀ hS
    omega
  have hPowEqAdd_4 : w₃ + τ + 2 * 2 ^ τ = Ω + 4 * ζ := by
    clear * - hw₃ hMulStrictBound_3 zeroLeCardDistinct hkkImpl hSingleEqFinsupp hl
    omega
  have hcon : 1000 + k.a + k.e + k.K + k.n₀ + k.cp + k4.x + k4.C + k4.C₂ + k4.C₃ + k4.n₀ + k4.β + k4.K +
      k4.C₃ * (2 * τ) ≤ μ := by
    clear * - hSingleEqFinsupp hS
    omega
  have fderivInProof_24 : 2 * τ ≤ k4.e' * ζ := by
    rw [he, hCardLeG_2]; ring_nf; omega
  let g : TacticDataInProof := ⟨ν, ζ, μ, τ, Γ, Ω, A₁, A₂, α₀, p, R, w₀, wbImpl, w₃, s₁, s₂⟩
  refine ⟨matrixInProof_659 k g (Γ + 2 * ζ) I₂ l l₂ (A₁ + I₂ + A₂ + (l + 1) + ζ) (Ω + Γ + A₁ + ζ), g, ?_, ?_,
    subAddCancelOneLeTwoPow k hμ _ _ _ _ _ _, rfl, h3⟩
  · exact ⟨hA₁, hA₂, hΓ, rfl, hα₀, hI₂, hl₂, hτ, hl, rfl, rfl, hw₀, hp, hR, mvPowerSeriesPderiv, rfl, hs₁, hs₂, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl⟩
  · have h10Impl : 10 * l ≤ μ := by omega
    exact ⟨⟨hν, hMulEqMulLeMulRight_2, hAddEqAddMem, hExpIdentity_9, h10Impl, hMulStrictBound_3⟩, ⟨zeroLeCardDistinct, hkkImpl⟩, hcon, hMulEqMulLeMulRight, fderivInProof_24, hPowEqAdd_4⟩

end ArithmeticProofFramework.DyadicCycleBound
