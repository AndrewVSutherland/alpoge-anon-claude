import P.ArithmeticHyperbolicity.RegularForms.BirationalData

noncomputable section

namespace Arithmetic.RegularForms

open Arithmetic.GeneralTypeModels

namespace algebraMapCharZeroMap

variable {L K : Type} [Field L] [Field K] [Algebra L K]

def ev {p : ℕ} (D : Fin p → Derivation L K K) : Module.Dual K (⋀[K]^p Ω[K⁄L]) :=
  exteriorPower.alternatingMapToDual K Ω[K⁄L] p fun a => (D a).liftKaehlerDifferential

lemma arithmeticIdentity_23 {p : ℕ} (D : Fin p → Derivation L K K) (y : Fin p → K) :
    ev D (Arithmetic.V.SchemeSetting.wedgeD L p y) = adjugateEqPerm D y := by
  rw [ev, Arithmetic.V.SchemeSetting.wedgeD, exteriorPower.alternatingMapToDual_apply_ιMulti, adjugateEqPerm,
    ← Matrix.det_transpose]
  congr 1
  ext i j
  simp

lemma sumIdentity_413 {t p : ℕ} (D : Fin p → Derivation L K K) (c : Fin t → K) (y : Fin t → Fin p → K) :
    ev D (natDegreeIdentity L c y) = ∑ a, c a * adjugateEqPerm D (y a) := by
  simp [natDegreeIdentity, map_sum, map_smul, arithmeticIdentity_23]

lemma isHomogeneousIffClosure {p : ℕ} (ω : ⋀[K]^p Ω[K⁄L]) :
    ∃ (t : ℕ) (c : Fin t → K) (y : Fin t → Fin p → K), ω = natDegreeIdentity L c y := by
  have hspanImpl := exteriorPower.ιMulti_span_of_span (R := K) (n := p)
    (hs := KaehlerDifferential.span_range_derivation L K)
  have hω : ω ∈ Submodule.span K (exteriorPower.ιMulti K p ''
      {a | Set.range a ⊆ Set.range (KaehlerDifferential.D L K)}) := by
    rw [hspanImpl]; trivial
  induction hω using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    choose y hy using fun i => ha ⟨i, rfl⟩
    have : a = fun i => KaehlerDifferential.D L K (y i) := funext fun i => (hy i).symm
    subst this
    exact ⟨1, fun _ => 1, fun _ => y, by simp [natDegreeIdentity, Arithmetic.V.SchemeSetting.wedgeD]⟩
  | zero => exact ⟨0, Fin.elim0, Fin.elim0, by simp [natDegreeIdentity]⟩
  | add x w _ _ hx hw =>
    obtain ⟨t, c, y, rfl⟩ := hx
    obtain ⟨t', c', y', rfl⟩ := hw
    refine ⟨t + t', Fin.append c c', Fin.append y y', ?_⟩
    simp [natDegreeIdentity, Fin.sum_univ_add, Fin.append_left, Fin.append_right]
  | smul r x _ hx =>
    obtain ⟨t, c, y, rfl⟩ := hx
    exact ⟨t, fun a => r * c a, y, by simp [natDegreeIdentity, Finset.smul_sum, mul_smul]⟩

def basisDerivation_4 {n : ℕ} {D : Fin n → Derivation L K K} {z : Fin n → K} (h : DetIdentityCondition D z) :
    Module.Basis (Fin n) K Ω[K⁄L] :=
  Module.Basis.mk (v := fun i => KaehlerDifferential.D L K (z i))
    (by
      rw [Fintype.linearIndependent_iff]
      intro g hg k
      have := congrArg (D k).liftKaehlerDifferential hg
      simpa [map_sum, h.1] using this)
    (by
      refine le_trans (le_of_eq (KaehlerDifferential.span_range_derivation L K).symm) ?_
      rw [Submodule.span_le]
      rintro _ ⟨w, rfl⟩
      rw [h.2 w]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))

lemma basisDerivationIdentity_3 {n : ℕ} {D : Fin n → Derivation L K K} {z : Fin n → K} (h : DetIdentityCondition D z)
    (w : K) (k : Fin n) : (basisDerivation_4 h).repr (KaehlerDifferential.D L K w) k = D k w := by
  have e : KaehlerDifferential.D L K w = ∑ i, D i w • basisDerivation_4 h i := by
    rw [h.2 w]; simp [basisDerivation_4]
  rw [e, Module.Basis.repr_sum_self]

lemma exteriorPowerEqPowersetCard {t p n : ℕ} {D : Fin n → Derivation L K K} {z : Fin n → K} (h : DetIdentityCondition D z)
    (c : Fin t → K) (y : Fin t → Fin p → K) (s : Set.powersetCard (Fin n) p) :
    ((basisDerivation_4 h).exteriorPower p).repr (natDegreeIdentity L c y) s =
      ∑ a, c a * adjugateEqPerm (D ∘ ⇑(Set.powersetCard.ofFinEmbEquiv.symm s)) (y a) := by
  rw [exteriorPower.basis_repr_apply]
  simp only [natDegreeIdentity, map_sum, map_smul, smul_eq_mul, Arithmetic.V.SchemeSetting.wedgeD,
    exteriorPower.ιMultiDual_apply_ιMulti, Module.Basis.coord_apply, basisDerivationIdentity_3, adjugateEqPerm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Matrix.det_transpose]
  rfl

end algebraMapCharZeroMap

theorem algebraMapCharZeroMap : SubalgebraIsFractionRingCondition_3 := by
  intro L K _ _ _ _ p
  refine ⟨fun ω => algebraMapCharZeroMap.isHomogeneousIffClosure ω,
    fun t t' c y c' y' => ⟨fun hf D => ?_, fun n D z h hJImpl => ?_⟩⟩
  · have := congrArg (algebraMapCharZeroMap.ev D) hf
    simpa [algebraMapCharZeroMap.sumIdentity_413] using this
  · refine ((algebraMapCharZeroMap.basisDerivation_4 h).exteriorPower p).ext_elem_iff.mpr fun s => ?_
    rw [algebraMapCharZeroMap.exteriorPowerEqPowersetCard, algebraMapCharZeroMap.exteriorPowerEqPowersetCard]
    exact hJImpl _ (Set.powersetCard.ofFinEmbEquiv.symm s).injective

end Arithmetic.RegularForms
