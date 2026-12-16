module

public import P.GaloisResidueFamilies.DepthFamilyConstruction.Depth
public import P.GaloisResidueFamilies.DepthFamilyConstruction.PowLeMatrix
public import P.ResidueConePoints.ProfileSpans.ConeIdentity
public import P.GaloisPrimeEstimates.ModulusChanges.ZModGtSubmodule
public import P.GaloisPrimeEstimates.AlgebraicIntegerResidues.CardNeZero
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AttachDifNeg
public import P.Framework.PrimePowerFiltrations.EquivariantRules.TacticTraceDivisibilityY
public import P.ResidueConePoints.TransvectionCones.AppIncGt

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.SumAntidiagonalSuccHbdTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

section propDecidableInProof
open ArithmeticProofFramework.PrimePowerModules
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : ArithmeticProofFramework.PrimePowerModules.PrimePowerFiltrationSystem D) {n : ℕ}

theorem coneIdentity_104 {σ : Type} [Fintype σ] [DecidableEq σ] {a : σ → ℕ → ℝ → ℝ≥0}
    (ha : ∀ α, MeasurableCondition n (a α)) {ϱ : ℝ≥0} (h1 : ∀ α, ∀ μ ∈ windowRange p, a α 0 μ ≤ ϱ) (u : σ → (ZMod (p ^ n))ˣ)
    {Δ : Type} {Z : MixedSampleSpace → Δ} (κ : σ → Δ → ZMod (p ^ n)) {E : MixedSampleSpace → σ → ZMod (p ^ n)} (hE : IsUniformLocal E)
    (hi : Indep E Z) :
    Cone.lNeCard S n a (fun ω α => (u α : ZMod (p ^ n)) * E ω α + κ α (Z ω)) ⊞₂ ϱ • entropyFiltration W Z =
      Cone.lNeCard S n a E ⊞₂ ϱ • entropyFiltration W Z := by
  classical
  obtain ⟨hEImpl, hi'⟩ := hi.mvPolynomialDvdAeval hE fun _ => Equiv.piCongrRight fun α => Units.mulLeft (u α)
  have key := addIdentity_10 (Cone.spanIdentityEqv S ha).eqv (Cone.hEAddMonoidHomGt S ha h1) hEImpl hi' fun d α => κ α d
  have hcoord : ∀ α, IsUniformLocal fun ω => E ω α := fun α =>
    hE.comp (cardEqFintypeCardCardSubtype (Pi.evalAddMonoidHom (fun _ : σ => ZMod (p ^ n)) α) fun y => ⟨fun _ => y, rfl⟩)
  have mkRep : Cone.lNeCard S n a (fun ω => (Equiv.piCongrRight fun α => Units.mulLeft (u α)) (E ω)) =
      Cone.lNeCard S n a E :=
    spanIdentity fun α _ => Cone.spanRangeIdentity_8 S (ha α) (u α) (hcoord α)
  rw [mkRep] at key
  exact key

end propDecidableInProof

theorem zModGtSubmodule_2 (w : PairMemDomUpperData L) {P : Nat.Primes} (hP : P ∈ w.submoduleAddSubmonoid) (n : ℕ) {ν : Type} [Fintype ν]
    [DecidableEq ν] {q : ν → ℕ} [∀ α, NeZero (q α)] (realInProof_31 : ∀ α, (P : ℕ) ^ n ≤ q α)
    {X : ∀ α, MixedSampleSpace → expIdentity w.D (q α)} (hX : IsUniformLocal fun o α => X α o) {Δ : Type} [Fintype Δ] {Z : MixedSampleSpace → Δ}
    (hZImpl : Loc Z) (hXZ : Indep (fun o α => X α o) Z) {ε₀ : ℝ}
    (hε₀ : ∀ α, (Fintype.card w.D : ℝ) * ((P : ℕ) ^ n : ℕ) / q α ≤ ε₀) :
    ∃ E : ν × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ n),
      w.ScCondition P n ε₀ E (fun α => w.submoduleInProof_5 1 (X α)) ∧ Indep (fun t i => E i t) Z := by
  classical
  haveI hm0 : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero n P.prop.ne_zero⟩
  set m := (P : ℕ) ^ n with hm
  obtain ⟨F, polynomialNode, hAevalEqDerivation, overIndep_2, hpr⟩ := indepLeCard (σ := ν) (m := m) (fun _ => w.linearIndependentMemSubmodule 1)
    (q := q) (X := X) hX hZImpl hXZ realInProof_31
  let e2 : ((α : ν) → expIdentity w.D m × (w.D → Fin (q α / m))) ≃
      (ν → expIdentity w.D m) × ((α : ν) → (w.D → Fin (q α / m))) :=
    { toFun := fun g => (fun u => (g u).1, fun u => (g u).2)
      invFun := fun p u => (p.1 u, p.2 u)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hMap_2 := ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory.submoduleIndep hAevalEqDerivation e2
  have hF : IsUniformLocal fun o (u : ν) => F u o :=
    ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory.submoduleSubmoduleHA (E' := fun o (u : ν) => polynomialNode u o) hMap_2
  let mvPolynomialInProof_19 : (L ≃ₐ[ℚ] L) → 𝓞 L →+* ZMod m := fun τ' =>
    (w.primesZMod P hP n).comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')
  have hb : Function.Bijective (euclideanSpaceSpace (w.linearIndependentMemSubmodule 1) mvPolynomialInProof_19) := w.bijectiveGtMulSemiringAction hP n
  refine ⟨fun i o => euclideanSpaceSpace (w.linearIndependentMemSubmodule 1) mvPolynomialInProof_19 (F i.1 o) i.2, ⟨?_, fun α τ' => ?_⟩, ?_⟩
  · convert expIdentityZModGt (w.linearIndependentMemSubmodule 1) mvPolynomialInProof_19 hb hF
  · have hrd : ∀ a, w.fractionRingAlgebraMap P n a = w.primesZMod P hP n a := fun a => by rw [PairMemDomUpperData.fractionRingAlgebraMap, dif_pos hP]; rfl
    have hg : ∀ a : 𝓞 L, w.fractionRingAlgebraMap P n (τ' • a) = mvPolynomialInProof_19 τ' a := fun a => by rw [hrd]; rfl
    have key : ∀ o, lieLeNorm (w.linearIndependentMemSubmodule 1) (X α o) =
        lieLeNorm (w.linearIndependentMemSubmodule 1) (F α o) + (m : ℤ) • ∑ j, ((polynomialNode α o j : ℕ) : ℤ) • w.linearIndependentMemSubmodule 1 j →
        euclideanSpaceSpace (w.linearIndependentMemSubmodule 1) mvPolynomialInProof_19 (F α o) τ' = w.fractionRingAlgebraMap P n (τ' • w.submoduleInProof_5 1 (X α) o) := by
      intro o ho
      rw [hg, PairMemDomUpperData.submoduleInProof_5, ho, map_add, map_zsmul, zModIdentity_17]
      simp only [euclideanSpaceSpace, ZMod.natCast_zmod_val, zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul,
        add_zero]
    calc eventProbability (fun o => euclideanSpaceSpace (w.linearIndependentMemSubmodule 1) mvPolynomialInProof_19 (F α o) τ' ≠ w.fractionRingAlgebraMap P n (τ' • w.submoduleInProof_5 1 (X α) o))
        ≤ eventProbability (fun o => lieLeNorm (w.linearIndependentMemSubmodule 1) (X α o) ≠
            lieLeNorm (w.linearIndependentMemSubmodule 1) (F α o) + (m : ℤ) • ∑ j, ((polynomialNode α o j : ℕ) : ℤ) • w.linearIndependentMemSubmodule 1 j) :=
          measureReal_mono (fun o ho h => ho (key o h))
      _ ≤ (Fintype.card w.D : ℝ) * (m : ℝ) / q α := hpr α
      _ ≤ ε₀ := hε₀ α
  · refine Indep.mono overIndep_2 (fun ω ω' h => ?_) (ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory.submoduleInjectiveSubmodule Z)
    have hF' : (fun α => F α ω) = fun α => F α ω' := congrArg (fun p => p.2.1) h
    funext i
    simp only [congrFun hF' i.1]

theorem zModEqSpan_5 (w : PairMemDomUpperData L) {P : Nat.Primes} (hSp : P ∈ w.submoduleAddSubmonoid) (h7 : 7 ≤ (P : ℕ)) (n : ℕ)
    [NeZero ((P : ℕ) ^ n)] {ν : Type} [Fintype ν] [DecidableEq ν] {A : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (hs : ∀ i, MeasurableCondition n (A i)) {ϱ : ℝ≥0} (h1 : ∀ i μ, A i 0 μ ≤ ϱ) {V V' : ν → MixedSampleSpace → 𝓞 L} {Δ : Type}
    [Fintype Δ] {Z : MixedSampleSpace → Δ} (hZImpl : Loc Z) (ε : ν → 𝓞 L) (hfix : ∀ α (σ : L ≃ₐ[ℚ] L), σ • ε α = ε α)
    (u : ν → (ZMod ((P : ℕ) ^ n))ˣ) (hu : ∀ α, (u α : ZMod ((P : ℕ) ^ n)) = w.fractionRingAlgebraMap P n (ε α))
    (infinitePlaceInProof : ν → Δ → 𝓞 L) {τ₀ τ₁ : ℝ} (E₀ : ν × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ n))
    (distInProof_12 : w.ScCondition P n τ₀ E₀ V) (hEZ : Indep (fun t i => E₀ i t) Z)
    (hV : ∀ α, eventProbability (fun o => V' α o ≠ ε α * V α o + infinitePlaceInProof α (Z o)) ≤ τ₁) :
    ∃ E : ν × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ n), w.ScCondition P n (τ₀ + τ₁) E V' ∧
      (boxSum Finset.univ fun i => w.derivationInProof.coneImpl P n (A i) (E i)) ⊞₂ ϱ • entropyFiltration (w.A.res P) Z =
        (boxSum Finset.univ fun i => w.derivationInProof.coneImpl P n (A i) (E₀ i)) ⊞₂ ϱ • entropyFiltration (w.A.res P) Z := by
  letI : DecidableEq ν := fun a b => Classical.propDecidable (a = b)
  letI : DecidableEq (L ≃ₐ[ℚ] L) := fun a b => Classical.propDecidable (a = b)
  obtain ⟨squarefreeInProof_10, hEV⟩ := distInProof_12
  set κ' : ν × (L ≃ₐ[ℚ] L) → Δ → ZMod ((P : ℕ) ^ n) := fun i c => w.fractionRingAlgebraMap P n (i.2 • infinitePlaceInProof i.1 c) with hκ'
  set U : ν × (L ≃ₐ[ℚ] L) → (ZMod ((P : ℕ) ^ n))ˣ := fun i => u i.1 with hU
  set E : ν × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ n) :=
    fun i o => (U i : ZMod ((P : ℕ) ^ n)) * E₀ i o + κ' i (Z o) with hE
  have hs₁ := Indep.mvPolynomialDvdAeval squarefreeInProof_10 hEZ fun _ => Equiv.piCongrRight fun i => Units.mulLeft (U i)
  have hs₂ := Indep.mvPolynomialDvdAeval hs₁.1 hs₁.2 fun c => Equiv.addRight fun i => κ' i c
  have hScIdentity_7 : IsUniformLocal (fun o i => E i o) := hs₂.1
  refine ⟨E, ⟨hScIdentity_7, fun α σ => ?_⟩, ?_⟩
  · have hb := ArithmeticProofFramework.ResidueGeometry.ENNRealIsDenseTheory.addBound_5 (hEV α σ) (hV α) (A := fun o =>
      E (α, σ) o ≠ w.fractionRingAlgebraMap P n (σ • V' α o)) (fun o h₁ h₂ => by
        simp only [not_not, ne_eq] at h₁ h₂ ⊢
        rw [h₂, smul_add, smul_mul', hfix, map_add, w.mulIdentity_25 hSp, ← hu, ← h₁]
        try rfl)
    linarith
  · have key := coneIdentity_104 (w.sys P h7) hs (fun i μ _ => h1 i μ) U κ' squarefreeInProof_10 hEZ
    have keyImpl := congrArg (w.core P).evalEqZero_2 key
    erw [(w.core P).coneIdentityMatrixEq, (w.core P).coneIdentityMatrixEq, (w.core P).isometryDistEqEq,
      (w.core P).rangeStepEq hZImpl] at keyImpl
    simp only [Cone.lNeCard, ZeroFreeHalfPlane.spanIdentity_10] at keyImpl
    simp only [ZeroFreeHalfPlane.PairMemDomUpperData.coneImpl, dif_pos h7]
    exact keyImpl

theorem cardLePow_62 (w : PairMemDomUpperData L) {sc : UltrafilterTendstoAtTopRepData} {c : ℕ} {B : ℝ} (hc : 1 ≤ c) {m q : ℕ} {a : MeasurableBddAboveCarrier L}
    (ha : lamInProof w sc c B m a) (hq : IntegralIdentityLogCondition w sc m q) {P : Nat.Primes} (hP : P ∈ sc.ω.S) :
    (Fintype.card w.D : ℝ) * ((P : ℕ) ^ m : ℕ) / q ≤ 7 / 8 * sc.τ ∧ (P : ℕ) ^ m ≤ q := by
  obtain ⟨-, -, g, ⟨⟨⟨-, hArithmeticActionMemSubmodule⟩, hW⟩, -, -, hAlgebraMapLeT⟩, -, -⟩ := ha
  obtain ⟨-, -, hPowBound_72, hLoBound_3, -⟩ := hW
  have hd1Impl : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.oneLeCard
  have hdc : (Fintype.card w.D : ℝ) ≤ w.algebraMapInProof := w.cardLeAlgebraMap
  have hT := sc.tEqLeSelfPowLe
  have hτ := sc.valuePos_2
  have hc1 : 1 ≤ w.algebraMapInProof := hd1Impl.trans hdc
  have hcl2 : w.algebraMapInProof ^ 2 ≤ w.algebraMapInProof ^ 10 := pow_le_pow_right₀ hc1 (by norm_num)
  have h2InProof_4 : 2 * w.algebraMapInProof ≤ sc.T + 1 := by nlinarith [sq_nonneg (w.algebraMapInProof - 1)]
  have isPreconnectedInProof_12 : sc.T ≤ sc.T ^ c := le_self_pow₀ (by linarith) (by omega)
  have hβ : sc.T ≤ g.β := isPreconnectedInProof_12.trans hPowBound_72
  have hExpPosIdentity : 0 < g.β := by linarith
  have hBaseIdentity_4 : 1 ≤ g.β * sc.T := by nlinarith
  have hlo : g.β * sc.T ≤ sc.lo := (le_self_pow₀ hBaseIdentity_4 (by omega)).trans hLoBound_3
  have hMulEqBy_15 : 1 ≤ g.β * sc.τ := by
    have := mul_le_mul_of_nonneg_left hArithmeticActionMemSubmodule hExpPosIdentity.le
    rwa [mul_inv_cancel₀ hExpPosIdentity.ne'] at this
  obtain ⟨-, hPY⟩ := sc.existsComputableEffectiveCase P hP
  have hP0 : (0 : ℝ) ≤ (P : ℕ) := Nat.cast_nonneg _
  have hSubringGtMvPolynomial : ((P : ℕ) : ℝ) ^ m ≤ sc.Y ^ m := pow_le_pow_left₀ hP0 hPY m
  have hPowEqLeTrans_37 : 0 ≤ sc.Y ^ m := (pow_nonneg hP0 m).trans hSubringGtMvPolynomial
  have hPowBound_79 : sc.Y ^ m * sc.lo ≤ q := hq.1
  have hP1 : (1 : ℝ) ≤ ((P : ℕ) : ℝ) ^ m := one_le_pow₀ (by exact_mod_cast P.2.one_lt.le)
  have hPowEqLeMulOfOneLeRight : sc.Y ^ m ≤ sc.Y ^ m * sc.lo := le_mul_of_one_le_right hPowEqLeTrans_37 (by linarith)
  refine ⟨?_, ?_⟩
  · rw [div_le_iff₀ (by linarith)]
    push_cast
    have s1 : (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ m ≤ (7 / 8 * sc.T) * sc.Y ^ m :=
      calc (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ m ≤ (Fintype.card w.D : ℝ) * sc.Y ^ m :=
            mul_le_mul_of_nonneg_left hSubringGtMvPolynomial (by linarith)
        _ ≤ (7 / 8 * sc.T) * sc.Y ^ m := mul_le_mul_of_nonneg_right (by linarith) hPowEqLeTrans_37
    have s2 : (7 / 8 * sc.T) * sc.Y ^ m ≤ (7 / 8 * sc.T) * sc.Y ^ m * (g.β * sc.τ) :=
      le_mul_of_one_le_right (mul_nonneg (by linarith) hPowEqLeTrans_37) hMulEqBy_15
    have s3Impl : 7 / 8 * sc.τ * (sc.Y ^ m * (g.β * sc.T)) ≤ 7 / 8 * sc.τ * (sc.Y ^ m * sc.lo) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlo hPowEqLeTrans_37) (by linarith)
    have s4Impl : 7 / 8 * sc.τ * (sc.Y ^ m * sc.lo) ≤ 7 / 8 * sc.τ * q :=
      mul_le_mul_of_nonneg_left hPowBound_79 (by linarith)
    have e1 : (7 / 8 * sc.T) * sc.Y ^ m * (g.β * sc.τ) = 7 / 8 * sc.τ * (sc.Y ^ m * (g.β * sc.T)) := by ring
    linarith
  · have : (((P : ℕ) ^ m : ℕ) : ℝ) ≤ q := by push_cast; linarith
    exact_mod_cast this

theorem distLePow_51 (w : PairMemDomUpperData L) {sd : UltrafilterTendstoAtTopRepData} (hc : w.algebraMapInProof ≤ sd.T) (hinImpl : w.subalgebraInProof sd.ω) {ν : Type} [Fintype ν]
    [DecidableEq ν] {A : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (hs : ∀ i, MeasurableCondition sd.n (A i)) {ϱ : ℝ≥0}
    (hLamBound_3 : ϱ ≤ 1) (h1 : ∀ i μ, A i 0 μ ≤ ϱ) {V V' : ν → MixedSampleSpace → 𝓞 L} {x x' : w.W.M.F}
    (hx' : w.SubmoduleZModCondition sd A V' x') (hx : w.SubmoduleZModCondition sd A V x) {Δ : Type} [Fintype Δ] {Z : MixedSampleSpace → Δ}
    (hZImpl : Loc Z) (hH : H Z ≤ sd.T ^ 2) (ε : ν → 𝓞 L)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1 ∨ ∃ k : ℕ, 0 < k ∧ (k : ℝ) < sd.lo ∧ ε i = k) (infinitePlaceInProof : ν → Δ → 𝓞 L)
    (hV : ∀ i, eventProbability (fun o => V' i o ≠ ε i * V i o + infinitePlaceInProof i (Z o)) ≤ sd.τ / 8)
    (hE : ∀ P ∈ sd.ω.S, ∃ E₀ : ν × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ sd.n),
      w.ScCondition P sd.n (7 / 8 * sd.τ) E₀ V ∧ Indep (fun t i => E₀ i t) Z) :
    dist (x' ⊞₂ ϱ • entropyFiltration w.W Z) (x ⊞₂ ϱ • entropyFiltration w.W Z) ≤ sd.e * sd.T ^ 2 := by
  letI : DecidableEq ν := fun a b => Classical.propDecidable (a = b)
  letI : DecidableEq (L ≃ₐ[ℚ] L) := fun a b => Classical.propDecidable (a = b)
  have hτ := sd.valuePos_2
  have key := distLePow_12 hc hinImpl hx' hx hZImpl hZImpl hH hH hLamBound_3 hLamBound_3 (η := 0) fun P hP => by
    have hSp : P ∈ w.submoduleAddSubmonoid := hinImpl hP
    have h7 : 7 ≤ (P : ℕ) := sd.ω.naturalInProof P hP
    have hPropDecidable : sd.lo ≤ (P : ℝ) := (sd.existsComputableEffectiveCase P hP).1
    obtain ⟨E₀, distInProof_12, hIndepIdentity_18⟩ := hE P hP
    have hunit : ∀ i, ∃ u : (ZMod ((P : ℕ) ^ sd.n))ˣ, (u : ZMod ((P : ℕ) ^ sd.n)) = w.fractionRingAlgebraMap P sd.n (ε i) ∧
        ∀ σ : L ≃ₐ[ℚ] L, σ • ε i = ε i := by
      intro i
      rcases hε i with h | h | ⟨k, hk0Impl, hPropDecidable_2, h⟩ <;> rw [h]
      · exact ⟨1, (w.derivativeEqNatDegree hSp _).symm, fun σ => by
          first | simp | exact map_one (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) σ)⟩
      · refine ⟨-1, ?_, fun σ => by simp⟩
        rw [map_neg, w.derivativeEqNatDegree hSp]
        simp
      · have coreInProof : k < (P : ℕ) := by exact_mod_cast hPropDecidable_2.trans_le hPropDecidable
        have hcop : Nat.Coprime k ((P     : ℕ) ^ sd.n) :=
          Nat.Coprime.pow_right _ ((Nat.coprime_comm).1
            ((Nat.Prime.coprime_iff_not_dvd P.2).2 (Nat.not_dvd_of_pos_of_lt hk0Impl coreInProof)))
        refine ⟨ZMod.unitOfCoprime k hcop, by rw [ZMod.coe_unitOfCoprime, w.zModIdentity_24 hSp], fun σ => ?_⟩
        first
          | (rw [← nsmul_one, smul_comm,  smul_one])
          | exact map_natCast (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) σ) k
    choose u hu hfix using hunit
    obtain ⟨E, idealSpan_49, hcone⟩ := zModEqSpan_5 w hSp h7 sd.n hs h1 hZImpl ε hfix u hu infinitePlaceInProof E₀ distInProof_12 hIndepIdentity_18 hV
    refine ⟨E, E₀, ⟨idealSpan_49.1, fun α σ => (idealSpan_49.2 α σ).trans (by linarith)⟩,
      ⟨distInProof_12.1, fun α σ => (distInProof_12.2 α σ).trans (by linarith)⟩, ?_⟩
    rw [w.polynomialIdentityEqRes_2 hSp hZImpl]
    exact ((congrArg (fun y => dist y _) hcone).trans (dist_self _)).le
  linarith

end ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.SumAntidiagonalSuccHbdTheory
