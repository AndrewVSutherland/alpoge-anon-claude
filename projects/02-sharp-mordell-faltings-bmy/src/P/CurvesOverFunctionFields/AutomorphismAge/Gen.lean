import P.CurvesOverFunctionFields.AutomorphismAge.SchemeSetting
import P.CurvesOverFunctionFields.AutomorphismAge.EtaleCoordinatesRing

noncomputable section

namespace Arithmetic.FunctionFieldCurves.AutomorphismAge

open Module Finset
open scoped NNReal Classical

namespace PowApplyEqSelfOfApplyEqSelfPrimTheory

variable {L : Type} [Field L] {S : FintFieldAlgRedData L} (G : IsUnitCondition S)

theorem gen (k : ℕ) (i i' : S.ι) (h : (G.σ ^ k) i = i') : ∃ φ : S.K i ≃ₐ[L] S.K i',
    (∀ f, (G.Φ ^ k) f i' = φ (f i)) ∧
      ∀ P, (G.π ^ k) ⟨i, P⟩ = ⟨i', P.injectiveIdentity_2 ⟨φ.toRingEquiv, .refl L, φ.commutes⟩⟩ := by
  induction k generalizing i' with
  | zero =>
    obtain rfl : i = i' := h
    exact ⟨.refl, fun _ => rfl, fun P => congrArg (Sigma.mk i) (PlaceImpl.pEqQ_8 (by ext a; rfl))⟩
  | succ k ih =>
    obtain ⟨φ, h1, h2⟩ := ih _ rfl
    rw [pow_succ', Equiv.Perm.mul_apply] at h
    subst h
    refine ⟨φ.trans (G.I.φ _), fun f => ?_, fun P => ?_⟩
    · rw [pow_succ', AlgEquiv.mul_apply]
      exact (G.map _ _).trans (by rw [h1]; rfl)
    · rw [pow_succ', Equiv.Perm.mul_apply, h2, G.colIdentity]
      exact congrArg (Sigma.mk _) (PlaceImpl.pEqQ_8 (by ext a; rfl))

theorem toPIdentity {k : ℕ} {i : S.ι} {φ ψ : S.K i ≃ₐ[L] S.K i} (h : G.PowFixesComponentVia k i φ) (h' : ∀ f, (G.Φ ^ k) f i = ψ (f i)) :
    ψ = φ := AlgEquiv.ext fun y => by
  simpa using (h' (Pi.single i y)).symm.trans (h.2.1 (Pi.single i y))

end PowApplyEqSelfOfApplyEqSelfPrimTheory

open PowApplyEqSelfOfApplyEqSelfPrimTheory in
theorem lamColIdentity : SchemeSettingIsCMConditionCondition_4 := by
  intro hC hS hA L _ S G e ζ lam D
  obtain ⟨hd, hcu, -, hfarImpl, hPar_8, -, hiso⟩ := hS L S
  obtain ⟨n1, n2Impl⟩ := (hiso S G.I).2 fun β => by rw [← G.colIdentity, ← G.colIdentity, G.topInProof]
  have k6 : ∀ (k : ℕ) i, (G.σ ^ k) i = i → ∃ φ, G.PowFixesComponentVia k i φ := fun k i h =>
    have ⟨φ, h1, h2⟩ := gen G k i i h
    ⟨φ, h, h1, h2⟩
  have k1Impl : G.σ ^ e = 1 := Equiv.ext fun i => by
    obtain ⟨φ, h, -⟩ := gen G e i _ rfl
    have := h (Pi.single i 1)
    rw [D.pow, Pi.single_eq_same, map_one, AlgEquiv.one_apply] at this
    by_contra h'
    rw [Pi.single_eq_of_ne (show (G.σ ^ e) i ≠ i from h')] at this
    exact zero_ne_one this
  have k4 : ∀ β, (G.π β ∈ S.rangeBound ↔ β ∈ S.rangeBound) ∧ (G.π β ∈ S.topIdentity ↔ β ∈ S.topIdentity) := fun β => by
    refine ⟨G.colIdentity β ▸ n1 β, ?_⟩
    rw [FintFieldAlgRedData.topIdentity, mem_filter, mem_filter, G.colIdentity, n1, ← (n2Impl β.1).1]
    rfl
  have fst : ∀ β, (G.π β).1 = G.σ β.1 := fun β => by rw [G.colIdentity]; rfl
  have topEquivFin : ∀ (k : ℕ) β, (G.π ^ k) β ∈ S.rangeBound ↔ β ∈ S.rangeBound := fun k β => by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, (k4 _).1, ih]
  have finrankEqSubmodule : ∀ k i φ, G.PowFixesComponentVia k i φ → ∀ m, G.PowFixesComponentVia (k * m) i (φ ^ m) := fun k i φ h m => by
    obtain ⟨ψ, hψ⟩ := k6 (k * m) i (by rw [pow_mul]; exact Equiv.Perm.pow_apply_eq_self_of_apply_eq_self h.1 m)
    rwa [toPIdentity G hψ (ψ := φ ^ m) ?_]
    clear hψ
    induction m with
    | zero => exact fun _ => rfl
    | succ m ih => exact fun f => by rw [Nat.mul_succ, add_comm, pow_add, AlgEquiv.mul_apply, h.2.1, ih, pow_succ',
        AlgEquiv.mul_apply]
  refine ⟨k1Impl, Equiv.ext fun ⟨i, P⟩ => ?_, fun k β => ?_, k4, fun β hβ => ?_, k6,
    fun k i φ h => ⟨fun ψ h' => toPIdentity G h h'.2.1, finrankEqSubmodule k i φ h, fun hi => ?_⟩,
    fun h => AlgEquiv.ext fun f => funext fun i => (h i).2.1 f⟩
  · obtain ⟨φ, h⟩ := k6 e i (by rw [k1Impl]; rfl)
    rw [h.2.2, ← toPIdentity G h (ψ := 1) fun f => by rw [D.pow]; rfl, ((hA L _ (S.X i)).1 P).1]
    rfl
  · induction k with
    | zero => exact ⟨rfl, rfl⟩
    | succ k ih =>
      simp only [pow_succ', Equiv.Perm.mul_apply]
      rw [fst, ih.1, ih.2, G.topInProof]
      exact ⟨rfl, rfl⟩
  · have h1 := (mem_filter.1 hβ).1
    have h2 := (k4 β).1.2 h1
    obtain ⟨a1, a2, -, a4Impl⟩ := hfarImpl β h1 ((hPar_8 D.primInProof β h1).2 hβ).1
    obtain ⟨-, -, -, b4Impl⟩ := hfarImpl _ h2 ((hPar_8 D.primInProof _ h2).2 ((k4 β).2.2 hβ)).1
    have ackBound_2 := (a4Impl _ (S.topMemRangeBound.2 a1)).2 (.inr rfl)
    rcases (b4Impl (S.topInProof (G.π (S.signIdentity β))) (S.topMemRangeBound.2 ((k4 _).1.2 a1))).1
      (by rw [← G.topInProof, ← G.topInProof, fst, fst, ackBound_2]) with h | h
    · exact (a2 (G.π.injective (S.injectiveTop h))).elim
    · exact (S.injectiveTop h).symm
  · have h1 := hd i
    have h2 : S.d i = 2 * genusImpl L (S.K i) - 2 + (S.wittVectorRangeBound i).asIdealEqP := by
      rw [FintFieldAlgRedData.d, EqnLocallyOpensToBaseData.mLeAdd, hC.ratFunc_7]
    refine ⟨D.pos, D.prim, (toPIdentity G (finrankEqSubmodule k i φ h e) fun f => ?_).symm, fun P => ?_, fun P => ?_, by omega, by omega,
      by omega⟩
    · rw [mul_comm, pow_mul, D.pow, one_pow]
      rfl
    · rw [hcu]
      split_ifs <;> simp
    · rw [hcu, hcu, ← h.2.2]
      simp only [topEquivFin]

end Arithmetic.FunctionFieldCurves.AutomorphismAge
