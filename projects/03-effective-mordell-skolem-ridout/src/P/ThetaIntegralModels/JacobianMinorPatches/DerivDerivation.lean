module
public import P.ThetaIntegralModels.JacobianMinorPatches.SubmonoidIsLocalizationCondition

public section

noncomputable section

namespace Arithmetic.AbelianHeights.MinorPatches

open Arithmetic.CharZeroOpensCondition

variable {A B K ι ν : Type} [CommRing A] [CommRing B] [Field K] [Algebra A B] [Algebra A K]
  [Algebra B K] [IsScalarTower A B K] (M : Submonoid A) [IsLocalization M B] {g : ℕ}

include B M in
private theorem isUnitAlgebraMap_4 {s : A} (hs : s ∈ M) : IsUnit (algebraMap A K s) := by
  rw [IsScalarTower.algebraMap_apply A B K]
  exact (IsLocalization.map_units B ⟨s, hs⟩).map _

include M in
private theorem algebraMapEqZero_5 (D : Derivation A K K) (b : B) :
    D (algebraMap B K b) = 0 := by
  obtain ⟨⟨a, s⟩, h⟩ := IsLocalization.surj M b
  have h' := congrArg (fun x => D (algebraMap B K x)) h
  simp only [map_mul, ← IsScalarTower.algebraMap_apply, Derivation.map_algebraMap,
    Derivation.leibniz, smul_eq_mul, mul_zero, zero_add] at h'
  exact ((isUnitAlgebraMap_4 (B := B) M s.2).mul_right_eq_zero).mp h'

private def derivationInProof_123 (D : Derivation A K K) : Derivation B K K :=
  Derivation.mk'
    { toFun := D
      map_add' := D.map_add
      map_smul' := fun b f => by
        rw [Algebra.smul_def, Derivation.leibniz, algebraMapEqZero_5 M, smul_zero,
          add_zero, RingHom.id_apply, smul_eq_mul, Algebra.smul_def] }
    fun f f' => D.leibniz f f'

private theorem derivationInProof_92 (D : Derivation A K K) (f : K) :
    derivationInProof_123 (B := B) M D f = D f :=
  rfl

private theorem iteratedPreimageBound_2 (y : ι → K) (m : ℕ) :
    iteratedPreimage A y m ≤ (iteratedPreimage B y m).restrictScalars A := by
  rw [iteratedPreimage, iteratedPreimage, Submodule.span_pow, Submodule.span_pow]
  exact Submodule.span_le_restrictScalars A B _

private theorem chartBound_2 (y : ι → K) (c : ι) :
    chartImpl A y c ≤ (chartImpl B y c).restrictScalars A :=
  Algebra.adjoin_le <| Set.range_subset_iff.2 fun a =>
    (Subalgebra.mem_restrictScalars A).2 (chartMembership y a c)

private theorem algebraMapMemChart (y : ι → K) (c : ι) {t : K} (ht : t ∈ chartImpl B y c) :
    ∃ s ∈ M, algebraMap A K s * t ∈ chartImpl A y c := by
  induction ht using Algebra.adjoin_induction with
  | mem x hx => exact ⟨1, M.one_mem, by rw [map_one, one_mul]; exact Algebra.subset_adjoin hx⟩
  | algebraMap b =>
    obtain ⟨⟨a, s⟩, h⟩ := IsLocalization.surj M b
    refine ⟨s, s.2, ?_⟩
    rw [IsScalarTower.algebraMap_apply A B K, ← map_mul, mul_comm, h,
      ← IsScalarTower.algebraMap_apply]
    exact Subalgebra.algebraMap_mem _ a
  | add x x' _ _ hx hx' =>
    obtain ⟨s, hs, h⟩ := hx
    obtain ⟨s', hs', h'⟩ := hx'
    refine ⟨s * s', M.mul_mem hs hs', ?_⟩
    convert add_mem (mul_mem (Subalgebra.algebraMap_mem (chartImpl A y c) s') h)
      (mul_mem (Subalgebra.algebraMap_mem _ s) h') using 1
    rw [map_mul]
    ring
  | mul x x' _ _ hx hx' =>
    obtain ⟨s, hs, h⟩ := hx
    obtain ⟨s', hs', h'⟩ := hx'
    refine ⟨s * s', M.mul_mem hs hs', ?_⟩
    convert mul_mem h h' using 1
    rw [map_mul]
    ring

private theorem algebraMapMemChart_2 {α : Type} [Finite α] (y : ι → K) (c : ι)
    {f : α → K} (hf : ∀ i, f i ∈ chartImpl B y c) :
    ∃ s ∈ M, ∀ i, algebraMap A K s * f i ∈ chartImpl A y c := by
  have := Fintype.ofFinite α
  choose s hs h using fun i => algebraMapMemChart M y c (hf i)
  refine ⟨∏ i, s i, prod_mem fun i _ => hs i, fun i => ?_⟩
  obtain ⟨r, hr⟩ := Finset.dvd_prod_of_mem s (Finset.mem_univ i)
  rw [hr, map_mul, mul_comm (algebraMap A K (s i)), mul_assoc]
  exact mul_mem (Subalgebra.algebraMap_mem _ r) (h i)

omit [IsLocalization M B] in
private def chartInProof_9 (y : ι → K) (c : ι) : chartImpl A y c →+* chartImpl B y c :=
  RingHom.codRestrict (chartImpl A y c).val.toRingHom (chartImpl B y c) fun t =>
    (Subalgebra.mem_restrictScalars A).1 (chartBound_2 y c t.2)

variable {y : ι → K}

private def derivDerivation_4 (P : DerivDerivationVolumeMinorData A ν g y) : DerivDerivationVolumeMinorData B ν g y where
  deriv j := derivationInProof_123 M (P.deriv j)
  carrierInProof_2 := P.carrierInProof_2
  volume := P.volume
  minor E := algebraMap A B (P.minor E)
  hAlgebraMapEqVolume E := by rw [← IsScalarTower.algebraMap_apply, P.hAlgebraMapEqVolume]
  hIdealEqTop := by
    change Ideal.span (Set.range (algebraMap A B ∘ P.minor)) = ⊤
    rw [Set.range_comp, ← Ideal.map_span, P.hIdealEqTop, Ideal.map_top]
  wronskian a b := by
    simp only [derivationInProof_92]
    refine Submodule.span_le_restrictScalars A B _ (Submodule.span_mono ?_ (P.wronskian a b))
    rintro _ ⟨w, hw, e, rfl⟩
    exact ⟨w, iteratedPreimageBound_2 (A := A) (B := B) y 2 hw, e, rfl⟩
  gradient c e := by
    simp only [derivationInProof_92]
    refine Submodule.span_le_restrictScalars A B _ (Submodule.span_mono ?_ (P.gradient c e))
    rintro _ ⟨w, hw, a, b, rfl⟩
    exact ⟨w, iteratedPreimageBound_2 (A := A) (B := B) y 2 hw, a, b, rfl⟩

private theorem derivDerivation_5 (P : DerivDerivationVolumeMinorData A ν g y) {c : ι}
    (hP : P.ChartDerivCondition c) : (derivDerivation_4 (B := B) M P).ChartDerivCondition c := by
  intro m u v huv
  obtain ⟨s, hs, h⟩ := algebraMapMemChart_2 (B := B) M y c
    (f := Sum.elim (fun i => (u i : K)) fun i => (v i : K)) (by rintro (i | i) <;> simp)
  set σ := algebraMap A K s with hσ
  let u' : Fin m → chartImpl A y c := fun i => ⟨σ * u i, h (.inl i)⟩
  let v' : Fin m → chartImpl A y c := fun i => ⟨σ * v i, h (.inr i)⟩
  have h0 := hP m u' v' fun j => by
    have hj := huv j
    simp only [derivDerivation_4, derivationInProof_92] at hj
    simp only [u', v', Derivation.leibniz, hσ, Derivation.map_algebraMap, smul_eq_mul,
      mul_zero, add_zero]
    rw [← hσ]
    calc ∑ i, σ * (u i : K) * (σ * P.deriv j (v i))
        = σ * σ * ∑ i, (u i : K) * P.deriv j (v i) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by rw [hj, mul_zero]
  let _ : Algebra (chartImpl A y c) (chartImpl B y c) := (chartInProof_9 y c).toAlgebra
  have : IsScalarTower A (chartImpl A y c) (chartImpl B y c) :=
    IsScalarTower.of_algebraMap_eq fun a => Subtype.ext rfl
  have : SMulCommClass B (chartImpl A y c) (chartImpl B y c) :=
    ⟨fun b a x => by simp only [Algebra.smul_def]; ring⟩
  have h1 := congrArg (KaehlerDifferential.map A B (chartImpl A y c) (chartImpl B y c)) h0
  simp only [map_sum, map_smul, KaehlerDifferential.map_D, map_zero] at h1
  set t : chartImpl B y c := algebraMap B (chartImpl B y c) (algebraMap A B s)
  have ht : IsUnit (t * t) :=
    have h := (IsLocalization.map_units B ⟨s, hs⟩).map (algebraMap B (chartImpl B y c))
    h.mul h
  have hcoe (x : chartImpl A y c) : (algebraMap (chartImpl A y c) (chartImpl B y c) x : K) = x := rfl
  have hu : ∀ i, algebraMap (chartImpl A y c) (chartImpl B y c) (u' i) = t * u i := fun i =>
    Subtype.ext (by simp [t, u', σ, hcoe, ← IsScalarTower.algebraMap_apply])
  have hvImpl : ∀ i, algebraMap (chartImpl A y c) (chartImpl B y c) (v' i) = t * v i := fun i =>
    Subtype.ext (by simp [t, v', σ, hcoe, ← IsScalarTower.algebraMap_apply])
  rw [← ht.smul_left_cancel, smul_zero, ← h1, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← algebraMap_smul (chartImpl B y c) (u' i), hu, hvImpl, Derivation.leibniz,
    Derivation.map_algebraMap, smul_zero, add_zero, smul_smul, smul_smul]
  congr 1
  ring

theorem derivDerivation_2 : SubmonoidIsLocalizationCondition_3 := by
  intro A B K ι ν _ _ _ _ _ _ _ M _ g y P
  exact ⟨derivDerivation_4 M P, fun _ _ => rfl, rfl, rfl, fun _ => rfl,
    fun _ => derivDerivation_5 M P⟩

end Arithmetic.AbelianHeights.MinorPatches
