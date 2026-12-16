import P.AbcPolynomialMethod.AllDegreesAbc.ArithmeticAllDegreesFormCondition

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.WeightedHomogenization.SizeCondition
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField modularFormCard

abbrev ArithmeticAllDegreesFormCarrier_2 (ι : Type) (s : ℕ) : Type := ι ⊕ Fin s ⊕ Fin s

abbrev ArithmeticAllDegreesFormCarrier_3 (κ : Type) (s : ℕ) : Type := κ ⊕ Fin s

variable {R : Type} [CommRing R] {ι κ : Type} {s : ℕ}

def elimInProof_25 (z : ι → R) (U V : Fin s → R) : ArithmeticAllDegreesFormCarrier_2 ι s → R := Sum.elim z (Sum.elim U V)

def mvPolynomialInProof_129 (ρ : κ → MvPolynomial ι R) (u : ℕ → ι) (m : Fin s → R) : ArithmeticAllDegreesFormCarrier_3 κ s →
    MvPolynomial (ArithmeticAllDegreesFormCarrier_2 ι s) R :=
  Sum.elim (fun i => rename Sum.inl (ρ i))
    fun j => C (m j) * X (Sum.inl (u j)) - X (Sum.inr (Sum.inl j)) * X (Sum.inr (Sum.inr j))

def inrInl_11 (u : ℕ → ι) (s : ℕ) : ℕ → ArithmeticAllDegreesFormCarrier_2 ι s := fun j =>
  if h : j < s then Sum.inr (Sum.inl ⟨j, h⟩) else Sum.inl (u j)

def elimInProof_28 (τ : ι → ℝ) : ArithmeticAllDegreesFormCarrier_2 ι s → ℝ := Sum.elim (fun l => τ l / 2) fun _ => 1 / 4

def arithmeticAllDegreesForm_12 (k : ℕ) : ℕ := 8 * k ^ 2

def finrankExp_3 (F : Type) [Field F] [NumberField F] : ℝ :=
  2 * (Module.finrank ℚ F : ℝ) ^ 2 * Real.exp (cfInProof F)

def InfinitePlaceFinrankExpCondition {F : Type} [Field F] [NumberField F] (x : 𝓞 F) (c : ℝ) : Prop :=
  ∀ w : InfinitePlace F, finrankExp_3 F * c ≤ w (x : F) ∧ w (x : F) ≤ 3 * finrankExp_3 F * c

def renameElimInr (K : Type) [CommRing K] (n : ℕ) {ι ι' : Type} (f : ι → ι') :
    idealMvPowerSeries K (fun _ : ι => n) →ₐ[K] idealMvPowerSeries K (fun _ : ι' => n) :=
  rename fun v : elimInr (fun _ : ι => n) => (⟨(f v.1.1, v.1.2), v.2⟩ : elimInr (fun _ : ι' => n))

end Arithmetic.AllDegreesForm.WeightedHomogenization.SizeCondition

end

end

section

open scoped NNReal BigOperators nonZeroDivisors
noncomputable section
namespace Arithmetic.AllDegreesForm.WeightedHomogenization.SizeCondition
open ArithmeticProofFramework MvPolynomial NumberField modularFormCard

def NumberFieldFractionalIdealCondition_5 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (I : FractionalIdeal (𝓞 F)⁰ F)
      (N : InfinitePlace F → ℝ), I ≠ 0 →
    (∀ w, 0 < N w) → ((FractionalIdeal.absNorm I : ℚ) : ℝ) ≤ ∏ w, N w ^ w.mult →
    ∃ u ∈ I, ∀ w : InfinitePlace F, finrankExp_3 F * N w ≤ w u ∧ w u ≤ 3 * finrankExp_3 F * N w

def NumberFieldExpCondition_5 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (u : 𝓞 F), u ≠ 0 →
    ∃ v : 𝓞 F, v ≠ 0 ∧ InfinitePlaceFinrankExpCondition (u * v) (Real.exp (normFinrank u))

def NumberFieldHouseCondition_6 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : 𝓞 F) (c : ℝ), 1 ≤ finrankExp_3 F * c →
      InfinitePlaceFinrankExpCondition x c →
    (∀ φ : F →+* ℂ, house (x : F) ≤ 3 * ‖φ x‖) ∧ house (x : F) ≤ 3 * finrankExp_3 F * c ∧
    Real.log (finrankExp_3 F * c) ≤ normFinrank x ∧ normFinrank x ≤ Real.log (3 * finrankExp_3 F * c)

def NumberFieldHouseCondition_5 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (u : 𝓞 F), u ≠ 0 → ∃ U V M : 𝓞 F,
    M * u = U * V ∧ M ≠ 0 ∧ (∀ φ : F →+* ℂ, house (U : F) ≤ 3 * ‖φ U‖) ∧ normFinrank u ≤ normFinrank U ∧
    varLocalHeight U ≤ varLocalHeight u + Real.log (9 * finrankExp_3 F) ∧ varLocalHeight V ≤ varLocalHeight u + Real.log (9 * finrankExp_3 F) ∧
    varLocalHeight M ≤ Real.log (9 * finrankExp_3 F ^ 2) ∧ normFinrank M ≤ Real.log (9 * finrankExp_3 F ^ 2)

end Arithmetic.AllDegreesForm.WeightedHomogenization.SizeCondition

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.WeightedHomogenization.SizeCondition
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

def PrimeCondition_18 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ν ν' κ κ' φ : Type) (n k k' s : ℕ)
    (ψ : idealMvPowerSeries K (fun _ : ν => n) →ₐ[K] idealMvPowerSeries K (fun _ : ν' => n)) (r : Pt p κ (idealMvPowerSeries K fun _ : ν => n))
    (r' : Pt p κ' (idealMvPowerSeries K fun _ : ν' => n)) (τ : ν → ℝ) (τ' : ν' → ℝ) (γ γ' : ℕ → ℝ)
    (U : ℕ → φ → idealMvPowerSeries K fun _ : ν => n) (U' : ℕ → φ → idealMvPowerSeries K fun _ : ν' => n),
    (submoduleDep p (fun _ : ν => n) K 1 k).map ψ.toLinearMap ≤ submoduleDep p (fun _ : ν' => n) K 1 k' →
    (∀ j < s, (submoduleDep p (fun _ : ν => n) K 1 k ⊓ submoduleDep p (fun _ : ν => n) K τ (γ j)).map ψ.toLinearMap ≤
      submoduleDep p (fun _ : ν' => n) K 1 k' ⊓ submoduleDep p (fun _ : ν' => n) K τ' (γ' j)) →
    (submoduleInProof_15 p K n k r).map ψ.toLinearMap ≤ submoduleInProof_15 p K n k' r' →
    (∀ j < s, ∀ f, Submodule.span K {ψ (U j f)} * (submoduleDep p (fun _ : ν => n) K 1 k).map ψ.toLinearMap ≤
      (Submodule.span K {U' j f} ⊔ submoduleInProof_15 p K n k' r') * submoduleDep p (fun _ : ν' => n) K 1 k') →
    (null p K n k r τ γ U s).map ψ.toLinearMap ≤ null p K n k' r' τ' γ' U' s

def PrimeSubmoduleDepCondition_2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι ι' : Type) (n : ℕ) (f : ι → ι') (ω : ι → ℝ)
      (ω' : ι' → ℝ)
    (c γ : ℝ), 0 ≤ c → (∀ l, ω' (f l) = c * ω l) →
    (submoduleDep p (fun _ : ι => n) K ω γ).map (renameElimInr K n f).toLinearMap ≤
        submoduleDep p (fun _ : ι' => n) K ω' (c * γ) ∧
    (submoduleDep_3 p (fun _ : ι => n) K ω γ).map (renameElimInr K n f).toLinearMap ≤
        submoduleDep_3 p (fun _ : ι' => n) K ω' (c * γ)

def PrimeCondition_12 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (S : Type) [CommRing S] [Algebra K S]
      (ι ι' : Type) (n : ℕ)
    (f : ι → ι') (z : Pt p ι' S) (G : idealMvPowerSeries K fun _ : ι => n),
    ev K (fun _ : ι' => n) z (renameElimInr K n f G) = ev K (fun _ : ι => n) (fun l => z (f l)) G

def PrimeGrpOverCondition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι ι' : Type) (n : ℕ) (f : ι → ι') (l : ι),
    renameElimInr K n f (grpOver p (fun _ : ι => n) K (X l)) = grpOver p (fun _ : ι' => n) K (X (f l))

def PrimeMvPolynomialCondition_11 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι ι' : Type) (n : ℕ) (f : ι → ι') (P : MvPolynomial ι (WittVectorSubfieldCarrier p)),
    eval₂ (WittVector.map C) (aevalIdentity p (fun _ : ι' => n) (ResidueGeometry.PrimeFieldClosure p)) (rename f P) =
      WittVector.map (renameElimInr (ResidueGeometry.PrimeFieldClosure p) n f).toRingHom
        (eval₂ (WittVector.map C) (aevalIdentity p (fun _ : ι => n) (ResidueGeometry.PrimeFieldClosure p)) P)

def PrimeWittVectorCondition_16 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι ι' κ κ' : Type) (n k k' : ℕ) (f : ι → ι')
      (e : κ → κ')
    (r : Pt p κ (idealMvPowerSeries K fun _ : ι => n)) (r' : Pt p κ' (idealMvPowerSeries K fun _ : ι' => n)), k ≤ k' →
    (∀ i, r' (e i) = WittVector.map (renameElimInr K n f).toRingHom (r i)) →
    (submoduleInProof_15 p K n k r).map (renameElimInr K n f).toLinearMap ≤ submoduleInProof_15 p K n k' r'

def PrimeSubfieldCondition_18 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ν κ : Type) (n k k' g : ℕ)
      (r : Pt p κ (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ν => n)) (i : κ)
    (m : WittVectorSubfieldCarrier p) (a b c : ν), 0 < n → IsUnit m → g ≤ k → 3 * k ≤ k' →
    r i = eval₂ (WittVector.map C) (aevalIdentity p (fun _ : ν => n) (ResidueGeometry.PrimeFieldClosure p))
        (C m * X a - X b * X c) →
    Submodule.span (ResidueGeometry.PrimeFieldClosure p) {grpOver p (fun _ : ν => n) (ResidueGeometry.PrimeFieldClosure p) (X a) ^ g} *
        submoduleDep p (fun _ : ν => n) (ResidueGeometry.PrimeFieldClosure p) 1 k ≤
      (Submodule.span (ResidueGeometry.PrimeFieldClosure p) {grpOver p (fun _ : ν => n) (ResidueGeometry.PrimeFieldClosure p) (X b) ^ g} ⊔
        submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) n k' r) * submoduleDep p (fun _ : ν => n) (ResidueGeometry.PrimeFieldClosure p) 1 k'

def PrimeMvPolynomialCondition_20 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι κ : Type) (n s k k' : ℕ) (z : ι → WittVectorSubfieldCarrier p)
      (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p))
    (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (U V m : Fin s → WittVectorSubfieldCarrier p),
    0 < n → 3 * k ≤ k' → (∀ j, IsUnit (m j)) → (∀ j < s, g j ≤ k) →
    SubmoduleSubfieldSubfieldCondition p n s k' (elimInProof_25 z U V) (mvPolynomialInProof_129 ρ u m) (inrInl_11 u s) g (elimInProof_28 τ)
        (fun j => γ j / 2) →
    SubmoduleSubfieldSubfieldCondition p n s k z ρ u g τ γ

end Arithmetic.AllDegreesForm.WeightedHomogenization.SizeCondition

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.WeightedHomogenization.SizeCondition
open ArithmeticProofFramework MvPolynomial NumberField modularFormCard

def NumberFieldLogCondition_12 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι : Type) (s : ℕ) (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι)
      (τ : ι → ℝ)
    (U V : Fin s → 𝓞 F), 0 < J → Real.log (9 * finrankExp_3 F) ≤ J / 4 →
    (∀ l, varLocalHeight (z l) ≤ τ l * J ∧ τ l ≤ 1 / 4) →
    (∀ j : Fin s, varLocalHeight (U j) ≤ varLocalHeight (z (u j)) + Real.log (9 * finrankExp_3 F) ∧
      varLocalHeight (V j) ≤ varLocalHeight (z (u j)) + Real.log (9 * finrankExp_3 F)) →
    ∀ l, varLocalHeight (elimInProof_25 z U V l) ≤ elimInProof_28 τ l * (2 * J) ∧ elimInProof_28 τ l ≤ 1 / 4

def NumberFieldMvPolynomialCondition_57 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) (s k Q Q' : ℕ) (J : ℝ) (z : ι → 𝓞 F)
    (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (U V m : Fin s → 𝓞 F), 1 ≤ k → Q' ≤ Q → 0 < J →
    (∀ i, TotalDegreeCoeffCondition k Q J (ρ i) ∧ eval z (ρ i) = 0) →
    (∀ j : Fin s, m j * z (u j) = U j * V j ∧ (Q' : ℝ) * varLocalHeight (m j) ≤ 2 * J) →
    ∀ i, TotalDegreeCoeffCondition (arithmeticAllDegreesForm_12 k) Q' (2 * J) (mvPolynomialInProof_129 ρ u m i) ∧ eval (elimInProof_25 z U V) (mvPolynomialInProof_129 ρ u m i) = 0

def NumberFieldLogCondition_11 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι : Type) (s k : ℕ) (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι)
      (g : ℕ → ℕ)
    (γ : ℕ → ℝ) (M : 𝓞 F) (U V m : Fin s → 𝓞 F), 1 ≤ k → s ≤ k → 0 < J →
    k * Real.log (9 * finrankExp_3 F ^ 2) ≤ J →
    (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (normFinrank (z (u j)) / J)) →
    M ≠ 0 → normFinrank M ≤ k * J →
    (∀ j : Fin s, m j ≠ 0 ∧ (∀ φ : F →+* ℂ, house (U j : F) ≤ 3 * ‖φ (U j)‖) ∧
      normFinrank (z (u j)) ≤ normFinrank (U j) ∧ normFinrank (m j) ≤ Real.log (9 * finrankExp_3 F ^ 2)) →
    (∀ j < s, g j ≤ arithmeticAllDegreesForm_12 k ∧
      (∀ φ : F →+* ℂ, house ((elimInProof_25 z U V (inrInl_11 u s j) : 𝓞 F) : F) ≤
        3 * ‖φ ((elimInProof_25 z U V (inrInl_11 u s j) : 𝓞 F) : F)‖) ∧
      0 ≤ γ j / 2 ∧ γ j / 2 + 1 / (arithmeticAllDegreesForm_12 k : ℝ) ≤
          g j * (normFinrank (elimInProof_25 z U V (inrInl_11 u s j)) / (2 * J))) ∧
    M * ∏ j, m j ≠ 0 ∧ normFinrank (M * ∏ j, m j) ≤ (arithmeticAllDegreesForm_12 k : ℝ) * (2 * J)

end Arithmetic.AllDegreesForm.WeightedHomogenization.SizeCondition

end

end

section

open scoped NNReal BigOperators nonZeroDivisors
noncomputable section
namespace Arithmetic.AllDegreesForm.WeightedHomogenization.SizeCondition
open ArithmeticProofFramework NumberField modularFormCard

namespace MemSpanSingletonSpanSingletonEqTheory

lemma valuePos_53 (F : Type) [Field F] [NumberField F] : 0 < finrankExp_3 F := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  unfold finrankExp_3
  positivity

lemma fractionalIdealLeInfinitePlace {F : Type} [Field F] [NumberField F] (u : 𝓞 F) :
    ((FractionalIdeal.absNorm (FractionalIdeal.spanSingleton (𝓞 F)⁰ (u : F)) : ℚ) : ℝ) ≤
      ∏ w : InfinitePlace F, Real.exp (normFinrank u) ^ w.mult := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  rw [FractionalIdeal.absNorm_span_singleton, Finset.prod_pow_eq_pow_sum, ← Real.exp_nat_mul,
    InfinitePlace.sum_mult_eq, normFinrank, mul_div_cancel₀ _ hd.ne', intLogHeight,
    Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _)), ← Algebra.coe_norm_int]
  push_cast
  exact le_max_right _ _

end MemSpanSingletonSpanSingletonEqTheory

theorem fractionalIdealSpanSingleton : ∀ (_ : NumberFieldFractionalIdealCondition_5), NumberFieldExpCondition_5 := by
  intro h F _ _ u hu
  have huF : (u : F) ≠ 0 := by exact_mod_cast hu
  obtain ⟨x, hx, hxw⟩ := h F (FractionalIdeal.spanSingleton (𝓞 F)⁰ (u : F))
      (fun _ => Real.exp (normFinrank u))
    (by rwa [Ne, FractionalIdeal.spanSingleton_eq_zero_iff]) (fun _ => Real.exp_pos _)
        (MemSpanSingletonSpanSingletonEqTheory.fractionalIdealLeInfinitePlace u)
  obtain ⟨v, rfl⟩ := (FractionalIdeal.mem_spanSingleton (𝓞 F)⁰).mp hx
  have hcast : ((u * v : 𝓞 F) : F) = v • (u : F) := by
    rw [Algebra.smul_def]; push_cast; ring
  refine ⟨v, ?_, fun w => by rw [hcast]; exact hxw w⟩
  rintro rfl
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
  have h1 := (hxw w).1
  rw [zero_smul, map_zero] at h1
  exact absurd h1 (not_le.mpr (mul_pos (MemSpanSingletonSpanSingletonEqTheory.valuePos_53 F) (Real.exp_pos _)))

end Arithmetic.AllDegreesForm.WeightedHomogenization.SizeCondition

end

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.WeightedHomogenization.SizeCondition
open NumberField

private lemma houseLeB {F : Type} [Field F] [NumberField F] (y : F) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ φ : F →+* ℂ, ‖φ y‖ ≤ B) : house y ≤ B := by
  rw [house_eq_sup']
  have : Finset.univ.sup' Finset.univ_nonempty (fun φ : F →+* ℂ => ‖φ y‖₊) ≤ ⟨B, hB⟩ :=
    Finset.sup'_le _ _ fun φ _ => (NNReal.coe_le_coe (r₂ := ⟨B, hB⟩)).mp (h φ)
  exact_mod_cast this

private lemma normInfinitePlace {F : Type} [Field F] [NumberField F] (x : 𝓞 F) :
    |((Algebra.norm ℤ x : ℤ) : ℝ)| = ∏ w : InfinitePlace F, w (x : F) ^ w.mult := by
  rw [InfinitePlace.prod_eq_abs_norm, ← Algebra.coe_norm_int]
  push_cast
  rfl

private lemma finrankLeNorm_4 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) (c : ℝ)
    (hc : 1 ≤ finrankExp_3 F * c)
    (hx : InfinitePlaceFinrankExpCondition x c) :
    (finrankExp_3 F * c) ^ Module.finrank ℚ F ≤ |((Algebra.norm ℤ x : ℤ) : ℝ)| ∧
      |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ (3 * finrankExp_3 F * c) ^ Module.finrank ℚ F := by
  rw [normInfinitePlace, ← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum,
    ← Finset.prod_pow_eq_pow_sum]
  refine ⟨Finset.prod_le_prod₀ (fun w _ => by positivity) fun w _ => ?_,
    Finset.prod_le_prod₀ (fun w _ => by positivity) fun w _ => ?_⟩
  · exact pow_le_pow_left₀ (by linarith) (hx w).1 _
  · exact pow_le_pow_left₀ (by positivity) (hx w).2 _

theorem hconjInfinitePlace : NumberFieldHouseCondition_6 := by
  intro F _ _ x c hc hx
  have hB : (0 : ℝ) ≤ 3 * finrankExp_3 F * c := by linarith
  have hconj : ∀ φ : F →+* ℂ, ‖φ x‖ ≤ 3 * finrankExp_3 F * c := fun φ => by
    rw [← InfinitePlace.apply]
    exact (hx _).2
  have logMax_18 : house (x : F) ≤ 3 * finrankExp_3 F * c := houseLeB _ hB hconj
  obtain ⟨hlo, hhi⟩ := finrankLeNorm_4 x c hc hx
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hN1 : 1 ≤ |((Algebra.norm ℤ x : ℤ) : ℝ)| := le_trans (one_le_pow₀ hc) hlo
  have hlpImpl : Arithmetic.intLogHeight (Algebra.norm ℤ x) = Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
    simp only [Arithmetic.intLogHeight, max_eq_right hN1]
  refine ⟨fun φ => ?_, logMax_18, ?_, ?_⟩
  · refine logMax_18.trans ?_
    have := (hx (InfinitePlace.mk φ)).1
    rw [InfinitePlace.apply] at this
    linarith
  · rw [Arithmetic.AllDegreesForm.normFinrank, hlpImpl, le_div_iff₀ hd, mul_comm, ← Real.log_pow]
    exact Real.log_le_log (by positivity) hlo
  · rw [Arithmetic.AllDegreesForm.normFinrank, hlpImpl, div_le_iff₀ hd, mul_comm, ← Real.log_pow]
    exact Real.log_le_log (by positivity) hhi

end Arithmetic.AllDegreesForm.WeightedHomogenization.SizeCondition

end

end

section

open NumberField Module
noncomputable section
namespace Arithmetic.AllDegreesForm.WeightedHomogenization.SizeCondition

namespace AffineOpensIdealSheafDataTheory

theorem logIdentity_44 (F : Type) [Field F] [NumberField F] :
    Real.log (finrankExp_3 F) = Real.log 2 + 2 * Real.log (finrank ℚ F) + cfInProof F := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold finrankExp_3
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul (by norm_num) (by positivity),
    Real.log_pow, Real.log_exp]
  push_cast
  ring

theorem valuePos_53 (F : Type) [Field F] [NumberField F] : 0 < finrankExp_3 F := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold finrankExp_3
  positivity

end AffineOpensIdealSheafDataTheory

end Arithmetic.AllDegreesForm.WeightedHomogenization.SizeCondition

end

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.WeightedHomogenization.SizeCondition
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

theorem keyNull : PrimeCondition_18 := by
  intro p _ K _ ν ν' κ κ' φ n k k' s ψ r r' τ τ' γ γ' U U' hD hB h0 hU
  have key : ∀ j, j ≤ s →
      (null p K n k r τ γ U j).map ψ.toLinearMap ≤ null p K n k' r' τ' γ' U' j := by
    intro j
    induction j with
    | zero =>
      intro _
      simp [null]
    | succ j ih =>
      intro hj
      have hjs : j < s := hj
      have ih' := ih (Nat.le_of_succ_le hj)
      rw [null, null, Submodule.map_sup]
      refine sup_le_sup ih' ?_
      refine (Submodule.map_inf_le _).trans (inf_le_inf (hB j hjs) ?_)
      refine le_iInf fun f => (Submodule.map_mono (iInf_le _ f)).trans ?_
      rw [Submodule.map_mul, Submodule.map_sup, Submodule.map_sup, Submodule.sup_mul,
          Submodule.sup_mul]
      refine sup_le (sup_le ?_ ?_) ?_
      · rw [Submodule.map_span, Set.image_singleton, AlgHom.toLinearMap_apply]
        have hA := hU j hjs f
        have hS : Submodule.span K {U' j f} ⊔ submoduleInProof_15 p K n k' r' ≤
            Submodule.span K {U' j f} ⊔ submoduleInProof_15 p K n k' r' ⊔ null p K n k' r' τ' γ' U' j :=
                le_sup_left
        exact hA.trans (mul_le_mul' hS le_rfl)
      · exact (mul_le_mul' h0 hD).trans (mul_le_mul' (le_sup_right.trans le_sup_left) le_rfl)
      · exact (mul_le_mul' ih' hD).trans (mul_le_mul' le_sup_right le_rfl)
  exact key s le_rfl

end Arithmetic.AllDegreesForm.WeightedHomogenization.SizeCondition

end

end

noncomputable section
namespace Arithmetic.AllDegreesForm.WeightedHomogenization.SizeCondition
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

theorem aevalRename : PrimeCondition_12 := by
  intro p _ K _ S _ _ ι ι' n f z G
  exact (aeval_rename _ _ G).trans rfl

end Arithmetic.AllDegreesForm.WeightedHomogenization.SizeCondition

end
