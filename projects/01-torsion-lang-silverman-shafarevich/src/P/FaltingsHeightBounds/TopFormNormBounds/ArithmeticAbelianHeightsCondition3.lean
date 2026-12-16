module
public import P.FaltingsHeightBounds.HeightConjectureDefs.ArithmeticAbelianHeightsCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

def ArithmeticAbelianHeightsCondition_106 {L' K' : Type} [Field L'] [Field K'] [Algebra L' K']
    (O : ValuationSubring K') (D : Derivation L' K' K') (F : IntermediateField L' K') (t : K') :
    Prop :=
  ∀ y ∈ F, y ≠ 0 → t * (y⁻¹ * D y) ∈ O

def CharZeroPrimeCondition_13 : Prop :=
  ∀ (L' K' : Type) [Field L'] [Field K'] [Algebra L' K'] [CharZero L'] (δ l : ℕ), l.Prime →
    ∀ (F : IntermediateField L' K') (O : ValuationSubring K'),
    IsDiscreteValuationRing (O.comap (algebraMap F K')) →
    HenselianLocalRing (O.comap (algebraMap F K')) → FiniteDimensional F K' →
    Module.finrank F K' ≤ δ → (l : K') ∈ O → (l : K')⁻¹ ∉ O →
    ∀ D : Derivation L' K' K', (∀ y ∈ F, D y ∈ F) → (∀ y ∈ F, y ≠ 0 → y⁻¹ * D y ∈ O) →
    ∀ x : K', x ≠ 0 →
      (l : K') ^ (if δ < l then 0 else 2 * padicValNat l δ.factorial + 2) * (x⁻¹ * D x) ∈ O

def ArithmeticAbelianHeightsCondition_435 : Prop :=
  CharZeroPrimeCondition_13 → CharZeroPrimeCondition

def CharZeroPrimeCondition_11 : Prop :=
  ∀ (L' K' : Type) [Field L'] [Field K'] [Algebra L' K'] [CharZero L'] (δ l : ℕ), l.Prime →
    ∀ (F : IntermediateField L' K') (O : ValuationSubring K'),
    IsDiscreteValuationRing (O.comap (algebraMap F K')) →
    HenselianLocalRing (O.comap (algebraMap F K')) → FiniteDimensional F K' →
    Module.finrank F K' ≤ δ → ∀ D : Derivation L' K' K', (∀ y ∈ F, D y ∈ F) →
    ∃ (N : Type) (_ : Field N) (_ : Algebra L' N) (_ : Algebra K' N)
      (_ : IsScalarTower L' K' N) (valuationSubringInProof_120 : ValuationSubring N) (SubmoduleNontrivialCondition : Derivation L' N N)
      (T : IntermediateField L' N) (k : ℕ) (M : ℕ → IntermediateField L' N),
      valuationSubringInProof_120.comap (algebraMap K' N) = O ∧
      (∀ z : K', SubmoduleNontrivialCondition (algebraMap K' N z) = algebraMap K' N (D z)) ∧
      F.map (IsScalarTower.toAlgHom L' K' N) ≤ T ∧
      ¬ l ∣ IntermediateField.relfinrank (F.map (IsScalarTower.toAlgHom L' K' N)) T ∧
      M 0 = T ∧
      (∀ i < k, M i ≤ M (i + 1) ∧ IntermediateField.relfinrank (M i) (M (i + 1)) = l) ∧
      M k = ⊤ ∧ k ≤ padicValNat l δ.factorial ∧
      (∀ E : IntermediateField L' N, F.map (IsScalarTower.toAlgHom L' K' N) ≤ E →
        ∀ y ∈ E, SubmoduleNontrivialCondition y ∈ E) ∧
      ∀ E : IntermediateField L' N, F.map (IsScalarTower.toAlgHom L' K' N) ≤ E →
        IsDiscreteValuationRing (valuationSubringInProof_120.comap (algebraMap E N)) ∧
          HenselianLocalRing (valuationSubringInProof_120.comap (algebraMap E N))

def CharZeroPrimeCondition_8 : Prop :=
  ∀ (L' K : Type) [Field L'] [Field K] [Algebra L' K] [CharZero L'] (l c : ℕ), l.Prime →
    ∀ (F M : IntermediateField L' K) (O : ValuationSubring K), F ≤ M →
    IsDiscreteValuationRing (O.comap (algebraMap F K)) →
    HenselianLocalRing (O.comap (algebraMap F K)) → ¬ l ∣ IntermediateField.relfinrank F M →
    (l : K) ∈ O → (l : K)⁻¹ ∉ O →
    ∀ D : Derivation L' K K, (∀ y ∈ F, D y ∈ F) → (∀ y ∈ M, D y ∈ M) →
    ArithmeticAbelianHeightsCondition_106 O D F ((l : K) ^ c) → ArithmeticAbelianHeightsCondition_106 O D M ((l : K) ^ c)

def CharZeroPrimeCondition_7 : Prop :=
  ∀ (L' K : Type) [Field L'] [Field K] [Algebra L' K] [CharZero L'] (l c : ℕ), l.Prime →
    ∀ (F M : IntermediateField L' K) (O : ValuationSubring K), F ≤ M →
    IsDiscreteValuationRing (O.comap (algebraMap F K)) →
    HenselianLocalRing (O.comap (algebraMap F K)) → IntermediateField.relfinrank F M = l →
    (l : K) ∈ O → (l : K)⁻¹ ∉ O →
    ∀ D : Derivation L' K K, (∀ y ∈ F, D y ∈ F) → (∀ y ∈ M, D y ∈ M) →
    ArithmeticAbelianHeightsCondition_106 O D F ((l : K) ^ c) → ArithmeticAbelianHeightsCondition_106 O D M ((l : K) ^ (c + 1))

def ArithmeticAbelianHeightsCondition_456 : Prop :=
  ArithmeticAbelianHeightsCondition_435 → CharZeroPrimeCondition_11 →
    CharZeroPrimeCondition_8 → CharZeroPrimeCondition_7 → CharZeroPrimeCondition

private theorem algebraMapInProof_120
    (hT : CharZeroPrimeCondition_11) (hm : CharZeroPrimeCondition_8)
    (hw : CharZeroPrimeCondition_7) : CharZeroPrimeCondition_13 := by
  intro L' K' _ _ _ _ δ l hl F O isDiscreteValuationRingComap_4 henselianLocalRingComap hfin hδ hValuationEqBy_7 relfinrankInProof_2 D hDF differentiableOnEqExp x hx
  obtain ⟨N, _, _, _, _, valuationSubringInProof_120, SubmoduleNontrivialCondition, T, k, M, appendInProof_8, hDN, onePointZMod_41, hHenselianLocalRing_4, hM0Impl, hHenselianLocalRing_3, hMk, hk, hDE, hE⟩ :=
    hT L' K' δ l hl F O isDiscreteValuationRingComap_4 henselianLocalRingComap hfin hδ D hDF
  have hmem : ∀ z : K', algebraMap K' N z ∈ valuationSubringInProof_120 ↔ z ∈ O := by
    intro z; rw [← appendInProof_8]; exact Iff.rfl
  have hcast : algebraMap K' N (l : K') = (l : N) := map_natCast _ _
  have hGLeLamIdentity : (l : N) ∈ valuationSubringInProof_120 := hcast ▸ (hmem _).2 hValuationEqBy_7
  have hByIdentity_821 : (l : N)⁻¹ ∉ valuationSubringInProof_120 := by
    rw [← hcast, ← map_inv₀, hmem]; exact relfinrankInProof_2
  have hbase : ArithmeticAbelianHeightsCondition_106 valuationSubringInProof_120 SubmoduleNontrivialCondition (F.map (IsScalarTower.toAlgHom L' K' N)) ((l : N) ^ 0) := by
    intro y hy hy0
    obtain ⟨z, hz, rfl⟩ := (IntermediateField.mem_map _).1 hy
    rw [IsScalarTower.toAlgHom_apply] at hy0 ⊢
    have hz0Impl : z ≠ 0 := by rintro rfl; exact hy0 (map_zero _)
    rw [pow_zero, one_mul, hDN, ← map_inv₀, ← map_mul, hmem]
    exact differentiableOnEqExp z hz hz0Impl
  have hF := hE _ le_rfl
  have primeFactorsInProof_6 := hm L' N l 0 hl _ T valuationSubringInProof_120 onePointZMod_41 hF.1 hF.2 hHenselianLocalRing_4 hGLeLamIdentity hByIdentity_821 SubmoduleNontrivialCondition (hDE _ le_rfl) (hDE T onePointZMod_41)
    hbase
  have hchain : ∀ i, i ≤ k → F.map (IsScalarTower.toAlgHom L' K' N) ≤ M i ∧
      ArithmeticAbelianHeightsCondition_106 valuationSubringInProof_120 SubmoduleNontrivialCondition (M i) ((l : N) ^ i) := by
    intro i
    induction i with
    | zero => intro _; rw [hM0Impl]; exact ⟨onePointZMod_41, primeFactorsInProof_6⟩
    | succ i ih =>
      intro hi
      obtain ⟨hle, hbdImpl⟩ := ih (by omega)
      obtain ⟨hMulEqOne_2, hrank⟩ := hHenselianLocalRing_3 i (by omega)
      have hLe_76 := hE _ hle
      exact ⟨hle.trans hMulEqOne_2, hw L' N l i hl (M i) (M (i + 1)) valuationSubringInProof_120 hMulEqOne_2 hLe_76.1 hLe_76.2 hrank hGLeLamIdentity hByIdentity_821
        SubmoduleNontrivialCondition (hDE _ hle) (hDE _ (hle.trans hMulEqOne_2)) hbdImpl⟩
  have hx' : algebraMap K' N x ≠ 0 := (map_ne_zero _).2 hx
  have htop := (hchain k le_rfl).2 (algebraMap K' N x) (by rw [hMk]; trivial) hx'
  rw [hDN, ← map_inv₀, ← map_mul, ← hcast, ← map_pow, ← map_mul, hmem] at htop
  have hAddLeLog : k ≤ (if δ < l then 0 else 2 * padicValNat l δ.factorial + 2) := by
    split_ifs with h
    · have h0 : padicValNat l δ.factorial = 0 :=
        padicValNat.eq_zero_of_not_dvd fun hd => by
          have := (Nat.Prime.dvd_factorial hl).1 hd; omega
      omega
    · omega
  rw [← Nat.sub_add_cancel hAddLeLog, pow_add, mul_assoc]
  exact O.mul_mem _ _ (O.pow_mem hValuationEqBy_7 _) htop

theorem algebraMapInProof_35 : ArithmeticAbelianHeightsCondition_456 :=
  fun hred hT hm hw => hred (algebraMapInProof_120 hT hm hw)

def CharZeroIntermediateFieldCondition_58 : Prop :=
  ∀ (L' N : Type) [Field L'] [Field N] [Algebra L' N] [CharZero L'] (F : IntermediateField L' N)
    (valuationSubringInProof_120 : ValuationSubring N), FiniteDimensional F N →
    IsDiscreteValuationRing (valuationSubringInProof_120.comap (algebraMap F N)) →
    HenselianLocalRing (valuationSubringInProof_120.comap (algebraMap F N)) →
    ∀ E : IntermediateField L' N, F ≤ E →
      IsDiscreteValuationRing (valuationSubringInProof_120.comap (algebraMap E N)) ∧
        HenselianLocalRing (valuationSubringInProof_120.comap (algebraMap E N))

def ArithmeticAbelianHeightsCondition_99 : Prop :=
  CharZeroIntermediateFieldCondition_58 → CharZeroPrimeCondition_11

def CharZeroIntermediateFieldCondition_60 : Prop :=
  ∀ (L' K' : Type) [Field L'] [Field K'] [Algebra L' K'] [CharZero L'] (F : IntermediateField L' K')
    (O : ValuationSubring K'), IsDiscreteValuationRing (O.comap (algebraMap F K')) →
    FiniteDimensional F K' → ∀ D : Derivation L' K' K', (∀ y ∈ F, D y ∈ F) →
    (∀ y ∈ F, y ≠ 0 → y⁻¹ * D y ∈ O) →
    ∃ (K₁ : Type) (_ : Field K₁) (_ : Algebra L' K₁) (_ : Algebra K' K₁)
      (_ : IsScalarTower L' K' K₁) (O₁ : ValuationSubring K₁) (D₁ : Derivation L' K₁ K₁)
      (F₁ : IntermediateField L' K₁),
      O₁.comap (algebraMap K' K₁) = O ∧
      (∀ z : K', D₁ (algebraMap K' K₁ z) = algebraMap K' K₁ (D z)) ∧
      IsDiscreteValuationRing (O₁.comap (algebraMap F₁ K₁)) ∧
      HenselianLocalRing (O₁.comap (algebraMap F₁ K₁)) ∧ FiniteDimensional F₁ K₁ ∧
      Module.finrank F₁ K₁ ≤ Module.finrank F K' ∧ (∀ y ∈ F₁, D₁ y ∈ F₁) ∧
      ∀ y ∈ F₁, y ≠ 0 → y⁻¹ * D₁ y ∈ O₁

def ArithmeticAbelianHeightsCondition_137 : Prop :=
  CharZeroIntermediateFieldCondition_60 → ArithmeticAbelianHeightsCondition_435

def CharZeroIntermediateFieldCondition_24 : Prop :=
  ∀ (L' N : Type) [Field L'] [Field N] [Algebra L' N] [CharZero L'] (F : IntermediateField L' N)
    (valuationSubringInProof_120 : ValuationSubring N), FiniteDimensional F N →
    IsDiscreteValuationRing (valuationSubringInProof_120.comap (algebraMap F N)) →
    ∀ E : IntermediateField L' N, F ≤ E → IsDiscreteValuationRing (valuationSubringInProof_120.comap (algebraMap E N))

def CharZeroIntermediateFieldCondition_37 : Prop :=
  ∀ (L' N : Type) [Field L'] [Field N] [Algebra L' N] [CharZero L'] (F : IntermediateField L' N)
    (valuationSubringInProof_120 : ValuationSubring N), FiniteDimensional F N →
    IsDiscreteValuationRing (valuationSubringInProof_120.comap (algebraMap F N)) →
    HenselianLocalRing (valuationSubringInProof_120.comap (algebraMap F N)) →
    ∀ E : IntermediateField L' N, F ≤ E → HenselianLocalRing (valuationSubringInProof_120.comap (algebraMap E N))

theorem arithmeticAbelianHeights_102 (hD : CharZeroIntermediateFieldCondition_24)
    (hH : CharZeroIntermediateFieldCondition_37) : CharZeroIntermediateFieldCondition_58 :=
  fun L' N _ _ _ _ F valuationSubringInProof_120 hfin isDiscreteValuationRingComap_4 henselianLocalRingComap E hE =>
    ⟨hD L' N F valuationSubringInProof_120 hfin isDiscreteValuationRingComap_4 E hE, hH L' N F valuationSubringInProof_120 hfin isDiscreteValuationRingComap_4 henselianLocalRingComap E hE⟩

def IsAlgebraicValuationSubringCondition : Prop :=
  ∀ (F Ω : Type) [Field F] [Field Ω] [Algebra F Ω], Algebra.IsAlgebraic F Ω →
    ∀ W₁ W₂ : ValuationSubring Ω, HenselianLocalRing (W₁.comap (algebraMap F Ω)) →
      W₁.comap (algebraMap F Ω) = W₂.comap (algebraMap F Ω) → W₁ = W₂

def ArithmeticAbelianHeightsCondition_102 : Prop :=
  IsAlgebraicValuationSubringCondition → CharZeroIntermediateFieldCondition_37

def CharZeroIntermediateFieldCondition_43 : Prop :=
  ∀ (L' K' : Type) [Field L'] [Field K'] [Algebra L' K'] [CharZero L'] (F : IntermediateField L' K')
    (O : ValuationSubring K'), IsDiscreteValuationRing (O.comap (algebraMap F K')) →
    FiniteDimensional F K' → ∀ D : Derivation L' K' K', (∀ y ∈ F, D y ∈ F) →
    (∀ y ∈ F, y ≠ 0 → y⁻¹ * D y ∈ O) →
    ∃ (M : Type) (_ : Field M) (_ : Algebra L' M) (_ : Algebra K' M)
      (_ : IsScalarTower L' K' M) (EvalElimCondition_2 : ValuationSubring M) (E : IntermediateField L' M)
      (derivationInProof_136 : Derivation L' E E),
      EvalElimCondition_2.comap (algebraMap K' M) = O ∧ F.map (IsScalarTower.toAlgHom L' K' M) ≤ E ∧
      (∀ (y : F) (hy : algebraMap K' M y ∈ E), ((derivationInProof_136 ⟨_, hy⟩ : E) : M) = algebraMap K' M (D y)) ∧
      IsDiscreteValuationRing (EvalElimCondition_2.comap (algebraMap E M)) ∧
      HenselianLocalRing (EvalElimCondition_2.comap (algebraMap E M)) ∧
      ∀ y : E, y ≠ 0 → ((y⁻¹ * derivationInProof_136 y : E) : M) ∈ EvalElimCondition_2

def ArithmeticAbelianHeightsCondition_123 : Prop := CharZeroIntermediateFieldCondition_43 → CharZeroIntermediateFieldCondition_60

def ValuationSubringHenselianLocalRing : Prop :=
  ∀ (F Ω : Type) [Field F] [Field Ω] [Algebra F Ω] (W₁ W₂ : ValuationSubring Ω),
    HenselianLocalRing (W₁.comap (algebraMap F Ω)) →
    W₁.comap (algebraMap F Ω) = W₂.comap (algebraMap F Ω) →
    ∀ (p : Polynomial F) (y : Ω), p.Monic → (∀ i, p.coeff i ∈ W₁.comap (algebraMap F Ω)) →
      Polynomial.aeval y p = 0 → W₁.valuation y < 1 → W₂.valuation (1 + y) < 1 → False

def ArithmeticAbelianHeightsCondition_193 : Prop :=
  ValuationSubringHenselianLocalRing → IsAlgebraicValuationSubringCondition

end Arithmetic.AbelianHeights
