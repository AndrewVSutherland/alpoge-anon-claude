import P.NumberFieldHouses.HouseAndTraceBounds.NumberFieldHouseCondition

noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module

def NumberFieldExpCondition_7 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F),
  TraceHouseCondition (id : 𝓞 F → 𝓞 F) x → x ≠ 0 → Real.exp (-cfInProof F) ≤ house x

def NumberFieldExpCondition_6 : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : F) (R ε : ℝ),
  0 ≤ R → 0 ≤ ε → 4 * R * ε < Real.exp (-cfInProof F) →
  ∃ (y : F) (I : Ideal (𝓞 F)), I ≠ ⊥ ∧
    (∀ s : 𝓞 F, s ∈ I ↔ TraceHouseCondition (id : 𝓞 F → 𝓞 F) ((s : F) * y)) ∧
    ∀ s : 𝓞 F, house (s : F) ≤ R →
      (∃ η, TraceHouseCondition (id : 𝓞 F → 𝓞 F) η ∧ house ((s : F) * g - η) ≤ ε) →
      s ∈ I ∧ house ((s : F) * (g - y)) ≤ ε

def ArithmeticAllDegreesFormCondition_75 : Prop := NumberFieldExpCondition_7 → NumberFieldExpCondition_6

def NumberFieldFinrankExpCondition : Prop := ∀ (F : Type) [Field F] [NumberField F] (R : ℝ), 0 ≤ R →
  (R / (4 * finrankExp F)) ^ finrank ℚ F ≤
    (({x : 𝓞 F | house (x : F) ≤ R}.ncard : ℕ) : ℝ)

def NumberFieldFinrankCondition_158 : Prop := ∀ (F : Type) [Field F] [NumberField F]
  (b : Fin (finrank ℚ F) → 𝓞 F) (G : ℝ), HouseFinrankCondition_2 b G →
  ∃ T : Finset F, (T.card : ℝ) ≤ (2 * finrank ℚ F * G) ^ finrank ℚ F ∧ (∀ t ∈ T, TraceHouseCondition b t) ∧
    ∀ g, TraceHouseCondition b g → ∃ t ∈ T, TraceHouseCondition (id : 𝓞 F → 𝓞 F) (g - t)

def NumberFieldIdealCondition_7 : Prop := ∀ (F : Type) [Field F] [NumberField F] (I : Ideal (𝓞 F))
  (ρ : InfinitePlace F → ℝ), I ≠ ⊥ → (∀ w, 0 ≤ ρ w) →
  (({s : 𝓞 F | s ∈ I ∧ ∀ w : InfinitePlace F, w (s : F) ≤ ρ w}.ncard : ℕ) : ℝ) ≤
    (1 + 4 * ((∏ w, ρ w ^ w.mult) / (Ideal.absNorm I : ℝ)) ^ ((finrank ℚ F : ℝ)⁻¹)) ^
      finrank ℚ F

def NumberFieldHouseCondition_4 : Prop := ∀ (F : Type) [Field F] [NumberField F] {ι : Type}
  (b : ι → 𝓞 F) (T : Finset F) (g : F) (R ε : ℝ),
  (∀ l, TraceHouseCondition b l → ∃ t ∈ T, TraceHouseCondition (id : 𝓞 F → 𝓞 F) (l - t)) →
  (({s : 𝓞 F | house (s : F) ≤ R ∧ HouseFinrankCondition b ((s : F) * g) ε}.ncard : ℕ) : ℝ) ≤
    T.card * (({s : 𝓞 F | house (s : F) ≤ 2 * R ∧
      ∃ η, TraceHouseCondition (id : 𝓞 F → 𝓞 F) η ∧ house ((s : F) * g - η) ≤ 2 * ε}.ncard : ℕ) : ℝ)

def ArithmeticAllDegreesFormCondition_64 : Prop := NumberFieldFinrankExpCondition → NumberFieldFinrankCondition_158 → NumberFieldIdealCondition_7 →
  NumberFieldHouseCondition_4 → NumberFieldExpCondition_6 → NumberFieldFinrankCondition_59

theorem arithmeticAllDegreesForm_67 (hl : NumberFieldExpCondition_7) (hlo : ArithmeticAllDegreesFormCondition_75)
    (hb : NumberFieldFinrankExpCondition) (hc : NumberFieldFinrankCondition_158) (hi : NumberFieldIdealCondition_7) (hn : NumberFieldHouseCondition_4)
    (h : ArithmeticAllDegreesFormCondition_64) : NumberFieldFinrankCondition_59 :=
  h hb hc hi hn (hlo hl)

end Arithmetic.AllDegreesForm
