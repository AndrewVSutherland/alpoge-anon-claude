module

public import P.Framework.SubmoduleSystems.MeasuredSystems.CauchySeqTendstoConstNhds
public import P.Framework.SubmoduleSystems.MeasuredSystems.SurjectiveIff

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.RelAddEdistTheory
universe u

variable {R : Type} [CommRing R] {ι κ : Type} [Fintype ι] [Fintype κ]

theorem relBound_63 {M : MeasuredSubmoduleSystem.{u} R} {A A' B B' : M.toSubmoduleSystem.Sub ι} (hA : M.rel A A' = 0)
    (hB : M.rel B' B = 0) :
    M.rel A B ≤ M.rel A' B' := by
  simpa [hA, hB] using (relBound_2 M A A' B).trans (add_le_add le_rfl (relBound_2 M A' B' B))

def congr (M : MeasuredSubmoduleSystem.{u} R) : M.toSubmoduleSystem.RealZMODCondition where
  le A B := M.rel A B = 0
  of_le := fun h => M.rel_eq_zero_of_le h
  trans {_ _ A B C} h h' := nonpos_iff_eq_zero.1
    ((relBound_63 (A := A) (A' := B) (B := C) h (M.rel_eq_zero_of_le le_rfl)).trans_eq h')
  inf C h := nonpos_iff_eq_zero.1 ((relBound_7 M _ _ C).trans_eq h)
  sup C h := nonpos_iff_eq_zero.1 ((relLeENNReal M _ _ C).trans_eq h)
  map t _ _ h := nonpos_iff_eq_zero.1 ((relBound_5 M t _ _).trans_eq h)
  comap t _ _ h := nonpos_iff_eq_zero.1 ((relBound_8 M t _ _).trans_eq h)

theorem infEqLeftInfLeRight {M : MeasuredSubmoduleSystem.{u} R} {N : SubmoduleSystem.{u} R} (φ : M.toSubmoduleSystem.Hom N)
    (hs : ∀ ι [Fintype ι], Function.Surjective (φ.app ι))
    {r : ∀ {ι : Type} [Fintype ι], N.Sub ι → N.Sub ι → ℝ≥0∞}
    (hr : ∀ ι [Fintype ι] A B, r (φ.app ι A) (φ.app ι B) = M.rel A B) : SubmoduleSystemRelSubRelMapData_2 N r := by
  constructor
  · intro ι _ X Y hXY
    obtain ⟨⟨a, rfl⟩, b, rfl⟩ := And.intro (hs ι X) (hs ι Y)
    rw [← inf_eq_left.2 hXY, ← InfHomClass.map_inf, hr]
    exact M.rel_eq_zero_of_le inf_le_right
  · intro ι _ X Y
    obtain ⟨⟨a, rfl⟩, b, rfl⟩ := And.intro (hs ι X) (hs ι Y)
    rw [← InfHomClass.map_inf, hr, hr, M.rel_inf]
  · intro ι _ X Y Z hZY hYX
    obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩, d, rfl⟩ := And.intro (hs ι X) (And.intro (hs ι Y) (hs ι Z))
    rw [← inf_eq_left.2 hYX, ← inf_eq_left.2 (le_inf hZY (hZY.trans hYX))]
    rw [← InfHomClass.map_inf, ← InfHomClass.map_inf, hr, hr, hr]
    exact M.rel_add inf_le_right inf_le_right
  · intro ι κ _ _ t X Y
    obtain ⟨⟨a, rfl⟩, b, rfl⟩ := And.intro (hs ι X) (hs κ Y)
    rw [← SubmoduleSystem.Hom.app_map, ← SupHomClass.map_sup, ← SubmoduleSystem.Hom.app_comap, hr, hr, M.rel_map]

private theorem monotoneIdentity_16 {α β F : Type*} [Lattice α] [Lattice β] [FunLike F α β]
    [SupHomClass F α β] {f : F} (hf : Function.Surjective f) {A : ℕ → β} (hA : Monotone A) :
    ∃ a : ℕ → α, Monotone a ∧ ∀ n, f (a n) = A n :=
  ⟨partialSups (Function.surjInv hf ∘ A), (partialSups _).monotone, fun n => by
    rw [← map_partialSups]; simpa [Function.surjInv_eq] using congrFun hA.partialSups_eq n⟩

theorem appFilterIff {M N : MeasuredSubmoduleSystem.{u} R} (hM : M.IsComplete) (φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem)
    (hs : ∀ ι [Fintype ι], Function.Surjective (φ.app ι))
    (hr : ∀ ι [Fintype ι] A B, N.rel (φ.app ι A) (φ.app ι B) = M.rel A B) : N.IsComplete := by
  constructor
  · intro ι _ A hA hb
    obtain ⟨a, ha, haAImpl⟩ := monotoneIdentity_16 (hs ι) hA
    obtain rfl := funext haAImpl
    obtain ⟨B, h₁, h₂⟩ := hM.up a ha (by simpa only [hr] using hb)
    exact ⟨φ.app ι B, fun n => by simpa only [hr] using h₁ n, by simpa only [hr] using h₂⟩
  · intro ι _ A hA hb
    obtain ⟨a, ha, haAImpl⟩ := monotoneIdentity_16 (α := (M.toSubmoduleSystem.Sub ι)ᵒᵈ)
      (β := (N.toSubmoduleSystem.Sub ι)ᵒᵈ) (f := InfHom.dual ⟨φ.app ι, map_inf _⟩) (hs ι ·) hA.dual_right
    obtain rfl : A = fun n => φ.app ι (OrderDual.ofDual (a n)) := funext fun n => (haAImpl n).symm
    obtain ⟨B, h₁, h₂⟩ := hM.down (fun n => OrderDual.ofDual (a n)) ha (by simpa only [hr] using hb)
    exact ⟨φ.app ι B, fun n => by simpa only [hr] using h₁ n, by simpa only [hr] using h₂⟩

theorem surjectiveEqRel (M : MeasuredSubmoduleSystem.{u} R) (h : M.IsComplete) :
    ∃ (N : CompleteMeasuredSubmoduleSystem.{u} R) (φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem),
    (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
    ∀ ι [Fintype ι] (A B : M.toSubmoduleSystem.Sub ι), N.rel (φ.app ι A) (φ.app ι B) = M.rel A B := by
  obtain ⟨N, φ, hs, hφ⟩ := SubmoduleSystem.surjectiveIff M.toSubmoduleSystem (RelAddEdistTheory.congr M)
  have key : ∀ {ι} [Fintype ι] {X Y : M.toSubmoduleSystem.Sub ι}, φ.app ι X = φ.app ι Y → M.rel X Y = 0 :=
    fun e => (hφ _ _ _).1 e.le
  let r : ∀ {ι : Type} [Fintype ι], N.Sub ι → N.Sub ι → ℝ≥0∞ := fun X Y =>
    M.rel (Function.surjInv (hs _) X) (Function.surjInv (hs _) Y)
  have hr (ι) [Fintype ι] (A B : M.toSubmoduleSystem.Sub ι) : r (φ.app ι A) (φ.app ι B) = M.rel A B := by
    have e := Function.surjInv_eq (hs ι)
    exact le_antisymm (relBound_63 (key (e _)) (key (e _).symm))
      (relBound_63 (key (e _).symm) (key (e _)))
  let P : MeasuredSubmoduleSystem.{u} R := MeasuredSubmoduleSystem.subringLinearMap N r (infEqLeftInfLeRight φ hs hr)
  refine ⟨{ toMeasuredSubmoduleSystem := P, strict := ?_, complete := appFilterIff (N := P) h φ hs hr },
    φ, hs, hr⟩
  intro ι _ X Y hXY
  obtain ⟨⟨a, rfl⟩, b, rfl⟩ := And.intro (hs ι X) (hs ι Y)
  exact (hφ ι a b).2 ((hr ι a b).symm.trans hXY)

section Extend
variable {M : SubmoduleSystem.{u} R} {N : MeasuredSubmoduleSystem.{u} R} {P : CompleteMeasuredSubmoduleSystem.{u} R} {φ : M.Hom N.toSubmoduleSystem} {ψ : M.Hom P.toSubmoduleSystem}
  {c : ℝ≥0}

theorem subGtApp_2 (hφ : ∀ B : N.toSubmoduleSystem.Sub ι, ∀ ε > 0, ∃ A, edist (φ.app ι A) B < ε)
    (B : N.toSubmoduleSystem.Sub ι) :
    ∃ A : ℕ → M.Sub ι, Tendsto (fun n => φ.app ι (A n)) atTop (𝓝 B) := by
  choose A hA using fun n : ℕ => hφ B (n : ℝ≥0∞)⁻¹ (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top n))
  exact ⟨A, tendsto_iff_edist_tendsto_0.2 <|
    tendsto_nhds_bot_mono' ENNReal.tendsto_inv_nat_nhds_zero fun n => (hA n).le⟩

theorem tendstoGtMul_3 {α : Type*} {l : Filter α} {a : α → ℝ≥0∞} {b : ℝ≥0∞} (c : ℝ≥0)
    (h : Tendsto a l (𝓝 b)) :
    Tendsto (fun x => c * a x) l (𝓝 (c * b)) :=
  ENNReal.Tendsto.const_mul h (Or.inr ENNReal.coe_ne_top)

private theorem edistIdentity_2
    (h : ∀ A B, P.rel (ψ.app ι A) (ψ.app ι B) = c * N.rel (φ.app ι A) (φ.app ι B))
    (A B : M.Sub ι) : edist (ψ.app ι A) (ψ.app ι B) = c * edist (φ.app ι A) (φ.app ι B) := by
  rw [edistEqRel, edistEqRel, h, h, mul_add]

theorem subGtApp
    (h : ∀ A B, P.rel (ψ.app ι A) (ψ.app ι B) = c * N.rel (φ.app ι A) (φ.app ι B))
    {B : N.toSubmoduleSystem.Sub ι} (hB : ∃ A : ℕ → M.Sub ι, Tendsto (fun n => φ.app ι (A n)) atTop (𝓝 B)) :
    ∃ C : P.toSubmoduleSystem.Sub ι, ∀ A : ℕ → M.Sub ι, Tendsto (fun n => φ.app ι (A n)) atTop (𝓝 B) →
      Tendsto (fun n => ψ.app ι (A n)) atTop (𝓝 C) := by
  obtain ⟨A₀, hA₀⟩ := hB
  obtain ⟨b, hb, hb₀⟩ := EMetric.cauchySeq_iff_le_tendsto_0.1 hA₀.cauchySeq
  have hc : CauchySeq fun n => ψ.app ι (A₀ n) := EMetric.cauchySeq_iff_le_tendsto_0.2
    ⟨fun k => (c : ℝ≥0∞) * b k, fun n m k hn hm =>
      (edistIdentity_2 h _ _).trans_le (mul_le_mul_right (hb n m k hn hm) _),
      by simpa using RelAddEdistTheory.tendstoGtMul_3 c hb₀⟩
  obtain ⟨C, hC⟩ := existsLimSig P.complete hc
  refine ⟨C, fun A hA => ?_⟩
  have h₁ := (RelAddEdistTheory.tendstoGtMul_3 c (hA.edist hA₀)).add (tendsto_iff_edist_tendsto_0.1 hC)
  rw [edist_self, mul_zero, zero_add] at h₁
  refine tendsto_iff_edist_tendsto_0.2 (tendsto_nhds_bot_mono' h₁ fun n => ?_)
  rw [← edistIdentity_2 h]
  exact edist_triangle _ _ _

theorem appEqRel
    (hφ : ∀ ι [Fintype ι] (B : N.toSubmoduleSystem.Sub ι), ∀ ε > 0, ∃ A, edist (φ.app ι A) B < ε)
    (h : ∀ ι [Fintype ι] A B, P.rel (ψ.app ι A) (ψ.app ι B) = c * N.rel (φ.app ι A) (φ.app ι B)) :
    ∃! χ : N.toSubmoduleSystem.Hom P.toSubmoduleSystem, (∀ ι [Fintype ι] A, χ.app ι (φ.app ι A) = ψ.app ι A) ∧
      ∀ ι [Fintype ι] A B, P.rel (χ.app ι A) (χ.app ι B) = c * N.rel A B := by
  choose a ha using fun ι [Fintype ι] (B : N.toSubmoduleSystem.Sub ι) => subGtApp_2 (hφ ι) B
  choose F hF using fun ι [Fintype ι] (B : N.toSubmoduleSystem.Sub ι) => subGtApp (h ι) ⟨_, ha ι B⟩
  have coneIdentity_58 (ι) [Fintype ι] (A : M.Sub ι) : F ι (φ.app ι A) = ψ.app ι A :=
    bEqC_2 (hF ι _ (fun _ => A) tendsto_const_nhds) tendsto_const_nhds
  let χ : N.toSubmoduleSystem.Hom P.toSubmoduleSystem :=
    { app := fun ι _ =>
        { toFun := F ι
          map_sup' := fun X Y => bEqC_2 (hF ι _ (fun n => a ι X n ⊔ a ι Y n)
            (by simpa only [SupHomClass.map_sup] using tendstoGt_11 (ha ι X) (ha ι Y)))
            (by simpa only [SupHomClass.map_sup] using
              tendstoGt_11 (hF ι _ _ (ha ι X)) (hF ι _ _ (ha ι Y)))
          map_inf' := fun X Y => bEqC_2 (hF ι _ (fun n => a ι X n ⊓ a ι Y n)
            (by simpa only [InfHomClass.map_inf] using tendstoGt_2 (ha ι X) (ha ι Y)))
            (by simpa only [InfHomClass.map_inf] using
              tendstoGt_2 (hF ι _ _ (ha ι X)) (hF ι _ _ (ha ι Y)))
          map_top' := by simpa using coneIdentity_58 ι ⊤
          map_bot' := by simpa using coneIdentity_58 ι ⊥ }
      app_map := fun t X => bEqC_2 (hF _ _ (fun n => (a _ X n).map t)
        (by simpa only [SubmoduleSystem.Hom.app_map] using tendstoGt_4 t (ha _ X)))
        (by simp only [SubmoduleSystem.Hom.app_map]; exact tendstoGt_4 t (hF _ _ _ (ha _ X)))
      app_comap := fun t Y => bEqC_2 (hF _ _ (fun n => (a _ Y n).comap t)
        (by simpa only [SubmoduleSystem.Hom.app_comap] using tendstoGtComapSubmodule t (ha _ Y)))
        (by simp only [SubmoduleSystem.Hom.app_comap]; exact tendstoGtComapSubmodule t (hF _ _ _ (ha _ Y))) }
  refine ⟨χ, ⟨coneIdentity_58, fun ι _ X Y => tendsto_nhds_unique
    (tendstoGtRel (hF ι _ _ (ha ι X)) (hF ι _ _ (ha ι Y))) ?_⟩, ?_⟩
  · simpa only [h] using RelAddEdistTheory.tendstoGtMul_3 c (tendstoGtRel (ha ι X) (ha ι Y))
  rintro χ' ⟨hχ, hAdjoinRootEqCoeff⟩
  refine SubmoduleSystem.Hom.ext fun ι _ X => bEqC_2 ?_ (hF ι _ _ (ha ι X))
  have hL : LipschitzWith c (χ'.app ι) := fun A B => by rw [edistEqRel, edistEqRel, hAdjoinRootEqCoeff, hAdjoinRootEqCoeff, mul_add]
  simpa only [Function.comp_def, hχ] using (hL.continuous.tendsto X).comp (ha ι X)
end Extend

end ArithmeticProofFramework.RelAddEdistTheory
