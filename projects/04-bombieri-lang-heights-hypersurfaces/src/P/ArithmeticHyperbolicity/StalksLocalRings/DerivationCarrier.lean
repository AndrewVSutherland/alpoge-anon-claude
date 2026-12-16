import P.ArithmeticHyperbolicity.StalksLocalRings.FormsOn

noncomputable section

open MvPolynomial Arithmetic.V.SchemeSetting

namespace Arithmetic.Hyperbolic.Log.XNePrimeSpectrumTheory

variable {k K : Type} [Field k] [Field K] [Algebra k K] {Y : Model k K} {b : Fin (Y.M + 1)}
  {q : PrimeSpectrum (Y.chartImpl b)}

theorem addMemLocalRing_2 {u w : K} (hu : u ∈ Y.localRingImpl b q) (hw : w ∈ Y.localRingImpl b q) :
    u + w ∈ Y.localRingImpl b q :=
  (subringInProof_109 Y b q).add_mem hu hw

theorem mulMemLocalRing {u w : K} (hu : u ∈ Y.localRingImpl b q) (hw : w ∈ Y.localRingImpl b q) :
    u * w ∈ Y.localRingImpl b q :=
  (subringInProof_109 Y b q).mul_mem hu hw

theorem localRingMembership_3 : (1 : K) ∈ Y.localRingImpl b q :=
  (subringInProof_109 Y b q).one_mem

theorem localRingMembership_9 : (0 : K) ∈ Y.localRingImpl b q :=
  (subringInProof_109 Y b q).zero_mem

theorem sumMemLocalRing {ι : Type} (s : Finset ι) {f : ι → K} (hf : ∀ i ∈ s, f i ∈ Y.localRingImpl b q) :
    ∑ i ∈ s, f i ∈ Y.localRingImpl b q :=
  (subringInProof_109 Y b q).sum_mem hf

theorem prodMemLocalRing {ι : Type} (s : Finset ι) {f : ι → K} (hf : ∀ i ∈ s, f i ∈ Y.localRingImpl b q) :
    ∏ i ∈ s, f i ∈ Y.localRingImpl b q :=
  (subringInProof_109 Y b q).prod_mem hf

theorem powMemLocalRing {u : K} (hu : u ∈ Y.localRingImpl b q) (m : ℕ) : u ^ m ∈ Y.localRingImpl b q :=
  (subringInProof_109 Y b q).pow_mem hu m

open Classical in
def localRingInProof (ψ : subringInProof_109 Y b q →+* ℂ) (w : K) : ℂ :=
  if h : w ∈ Y.localRingImpl b q then ψ ⟨w, h⟩ else 0

variable (ψ : subringInProof_109 Y b q →+* ℂ)

theorem localRingIdentity_7 {w : K} (h : w ∈ Y.localRingImpl b q) : localRingInProof ψ w = ψ ⟨w, h⟩ := by
  classical
  simp only [localRingInProof]
  exact dite_eq_left h

theorem localRingIdentity_6 {u w : K} (hu : u ∈ Y.localRingImpl b q) (hw : w ∈ Y.localRingImpl b q) :
    localRingInProof ψ (u + w) = localRingInProof ψ u + localRingInProof ψ w := by
  rw [localRingIdentity_7 ψ (addMemLocalRing_2 hu hw), localRingIdentity_7 ψ hu, localRingIdentity_7 ψ hw, ← map_add]
  rfl

theorem localRingIdentity {u w : K} (hu : u ∈ Y.localRingImpl b q) (hw : w ∈ Y.localRingImpl b q) :
    localRingInProof ψ (u * w) = localRingInProof ψ u * localRingInProof ψ w := by
  rw [localRingIdentity_7 ψ (mulMemLocalRing hu hw), localRingIdentity_7 ψ hu, localRingIdentity_7 ψ hw, ← map_mul]
  rfl

theorem localRingEqOne : localRingInProof ψ 1 = 1 := by
  rw [localRingIdentity_7 ψ localRingMembership_3, ← map_one ψ]
  rfl

theorem localRingEqZero : localRingInProof ψ 0 = 0 := by
  rw [localRingIdentity_7 ψ localRingMembership_9, ← map_zero ψ]
  rfl

theorem localRingIdentity_5 {ι : Type} (s : Finset ι) {f : ι → K} (hf : ∀ i ∈ s, f i ∈ Y.localRingImpl b q) :
    localRingInProof ψ (∑ i ∈ s, f i) = ∑ i ∈ s, localRingInProof ψ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using localRingEqZero ψ
  | insert j s hj ih =>
    have hs : ∀ i ∈ s, f i ∈ Y.localRingImpl b q := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert hj, Finset.sum_insert hj,
      localRingIdentity_6 ψ (hf j (Finset.mem_insert_self j s)) (sumMemLocalRing s hs), ih hs]

theorem localRingIdentity_3 {ι : Type} (s : Finset ι) {f : ι → K} (hf : ∀ i ∈ s, f i ∈ Y.localRingImpl b q) :
    localRingInProof ψ (∏ i ∈ s, f i) = ∏ i ∈ s, localRingInProof ψ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using localRingEqOne ψ
  | insert j s hj ih =>
    have hs : ∀ i ∈ s, f i ∈ Y.localRingImpl b q := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert hj, Finset.prod_insert hj,
      localRingIdentity ψ (hf j (Finset.mem_insert_self j s)) (prodMemLocalRing s hs), ih hs]

theorem localRingIdentity_2 {u : K} (hu : u ∈ Y.localRingImpl b q) (m : ℕ) :
    localRingInProof ψ (u ^ m) = localRingInProof ψ u ^ m := by
  rw [localRingIdentity_7 ψ (powMemLocalRing hu m), localRingIdentity_7 ψ hu, ← map_pow]
  rfl

theorem localRingIdentity_4 [Algebra k ℂ] {φ : Y.chartImpl b →ₐ[k] ℂ}
    (hψ : ∀ w : Y.chartImpl b, ψ ⟨w, wMemLocalRing Y b q w.2⟩ = φ w) (w : Y.chartImpl b) :
    localRingInProof ψ w = φ w := by
  rw [localRingIdentity_7 ψ (wMemLocalRing Y b q w.2), hψ]

def derivationCarrier_3 (y : K) : DerivationCarrier k K →ₗ[K] K where
  toFun w := arithmeticHyperbolic_3 w y
  map_add' u w := by
    simp only [arithmeticHyperbolic_3, Prod.fst_add, Prod.snd_add, Derivation.add_apply]
    ring
  map_smul' c w := by
    simp only [arithmeticHyperbolic_3, Prod.smul_fst, Prod.smul_snd, Derivation.smul_apply, smul_eq_mul,
      RingHom.id_apply]
    ring

theorem derivationCarrierIdentity (y : K) (w : DerivationCarrier k K) : derivationCarrier_3 y w = arithmeticHyperbolic_3 w y := rfl

theorem submoduleChartIffChart_4 {J : Submodule (Y.chartImpl b) K} {w : DerivationCarrier k K} :
    w ∈ submoduleChart Y b J ↔ (∀ a ∈ Y.chartImpl b, w.1 a ∈ Y.chartImpl b) ∧ (∀ h ∈ J, w.1 h ∈ J) ∧
      w.2 + w.1 (Y.x b) / Y.x b ∈ Y.chartImpl b :=
  Iff.rfl

theorem submoduleChartIffChart {N : Submodule (Y.chartImpl b) (DerivationCarrier k K)}
    {ω : Module.Dual K (DerivationCarrier k K)} : ω ∈ submoduleChart_3 Y b N ↔ ∀ w ∈ N, ω w ∈ Y.chartImpl b :=
  Iff.rfl

theorem chartMembership_4 {J : Submodule (Y.chartImpl b) K} {w : DerivationCarrier k K}
    (hw : w ∈ submoduleChart Y b J) (l : Fin (Y.M + 1)) : arithmeticHyperbolic_3 w (Y.x l) / Y.x b ∈ Y.chartImpl b := by
  obtain ⟨h1, -, h3⟩ := submoduleChartIffChart_4.mp hw
  have hb := Y.x_ne b
  have key : arithmeticHyperbolic_3 w (Y.x l) / Y.x b =
      w.1 (Y.x l / Y.x b) + Y.x l / Y.x b * (w.2 + w.1 (Y.x b) / Y.x b) := by
    rw [Derivation.leibniz_div]
    simp only [arithmeticHyperbolic_3, smul_eq_mul]
    field_simp
    ring
  rw [key]
  exact add_mem (h1 _ (chartMembership Y b l)) (mul_mem (chartMembership Y b l) h3)

theorem chartEqSum {s : ℕ} {f : Fin s → K} {u : K}
    (hu : u ∈ Submodule.span (Y.chartImpl b) (Set.range f)) :
    ∃ r : Fin s → Y.chartImpl b, u = ∑ j, (r j : K) * f j := by
  obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun (Y.chartImpl b)).mp hu
  exact ⟨r, by rw [← hr]; rfl⟩

theorem localRingEqZero_2 {s : ℕ} {f : Fin s → K} (hf : ∀ j, f j ∈ Y.chartImpl b)
    (h0 : ∀ j, localRingInProof ψ (f j) = 0) {u : K} (hu : u ∈ Submodule.span (Y.chartImpl b) (Set.range f)) :
    localRingInProof ψ u = 0 := by
  obtain ⟨r, rfl⟩ := chartEqSum hu
  have hm : ∀ j, (r j : K) ∈ Y.localRingImpl b q := fun j => wMemLocalRing Y b q (r j).2
  have hf' : ∀ j, f j ∈ Y.localRingImpl b q := fun j => wMemLocalRing Y b q (hf j)
  rw [localRingIdentity_5 ψ _ fun j _ => mulMemLocalRing (hm j) (hf' j)]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [localRingIdentity ψ (hm j) (hf' j), h0 j, mul_zero]

end Arithmetic.Hyperbolic.Log.XNePrimeSpectrumTheory
