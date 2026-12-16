module
public import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.ComapSubmodule
public import P.Framework.GaussianModelRealization.TaggedFunctionalRealization.RelInfComm

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace ArithmeticProofFramework.DepCondition
open SubmoduleSystem SubmoduleSystem.Sub
universe u
variable {R : Type} [CommRing R] {M : MeasuredSubmoduleSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem leAntisymmLeIInfEq {f g : ℕ → ℝ≥0∞} (hf : Antitone f) (hg : Antitone g) (q : ℕ)
    (h : ∀ n, q ≤ n → f n = g n) : ⨅ n, f n = ⨅ n, g n := by
  rw [← hf.iInf_nat_add q, ← hg.iInf_nat_add q]
  exact iInf_congr fun n => h _ (Nat.le_add_left q n)

variable (M) in
def lengthInProof (A B : ℕ → M.toSubmoduleSystem.Sub ι) : ℝ≥0∞ := ⨆ q, ⨅ q', M.rel (A q') (B q)

variable {A B C : ℕ → M.toSubmoduleSystem.Sub ι}

theorem valueEqZero_527 (h : ∀ q, ∃ q', A q' ≤ B q) : lengthInProof M A B = 0 :=
  nonpos_iff_eq_zero.1 (iSup_le fun q => let ⟨q', hq⟩ := h q; (iInf_le _ q').trans (M.rel_eq_zero_of_le hq).le)

theorem keyFinBoundEq {A' B' : ℕ → M.toSubmoduleSystem.Sub κ} (hA : Antitone A) (hA' : Antitone A')
    (h : ∀ q q', q ≤ q' → M.rel (A q') (B q) = M.rel (A' q') (B' q)) : lengthInProof M A B = lengthInProof M A' B' :=
  iSup_congr fun q => leAntisymmLeIInfEq (fun _ _ h => M.relBound_3 (hA h) _)
    (fun _ _ h => M.relBound_3 (hA' h) _) q (h q)

theorem addBound_346 (A B C : ℕ → M.toSubmoduleSystem.Sub ι) : lengthInProof M A C ≤ lengthInProof M A B + lengthInProof M B C := by
  refine iSup_le fun q => ?_
  calc ⨅ n, M.rel (A n) (C q) ≤ ⨅ q', (lengthInProof M A B + M.rel (B q') (C q)) := le_iInf fun q' =>
        (iInf_mono fun n => M.relBound_2 _ (B q') _).trans <| ENNReal.iInf_add.ge.trans <|
          add_le_add (le_iSup (fun q => ⨅ n, M.rel (A n) (B q)) q') le_rfl
    _ = lengthInProof M A B + ⨅ q', M.rel (B q') (C q) := ENNReal.add_iInf.symm
    _ ≤ _ := by gcongr; exact le_iSup (fun q => ⨅ q', M.rel (B q') (C q)) q

theorem addIdentity_181 (hA : Antitone A) (hB : Antitone B) (hC : Antitone C) (hCB : ∀ q, C q ≤ B q)
    (hBA : ∀ q, B q ≤ A q) : lengthInProof M A C = lengthInProof M A B + lengthInProof M B C := by
  refine le_antisymm (addBound_346 A B C) ?_
  unfold lengthInProof
  refine (ENNReal.iSup_add_iSup_of_monotone
    (fun _ _ h => iInf_mono fun n => M.relBound (A n) (hB h))
    (fun _ _ h => iInf_mono fun n => M.relBound (B n) (hC h))).trans_le
    (iSup_mono fun q => le_iInf fun q' => ?_)
  have split : M.rel (A (max q q')) (C q) =
      M.rel (A (max q q')) (B q) + M.rel (A (max q q') ⊓ B q) (C q) := by
    rw [← M.rel_inf _ (C q), M.rel_add (inf_le_inf_left _ (hCB q)) inf_le_left, M.rel_inf]
    congr 1
    exact M.relIdentity_3 (by
      rw [inf_eq_right.2 (inf_le_inf_left _ (hCB q)), inf_assoc, inf_eq_right.2 (hCB q)])
  refine le_trans ?_ (M.relBound_3 (hA (le_max_right q q')) _)
  rw [split]
  exact add_le_add (iInf_le _ _)
    ((iInf_le _ _).trans (M.relBound_3 (le_inf (hBA _) (hB (le_max_left q q'))) _))

variable {P : ℕ → M.toSubmoduleSystem.Sub Unit} (hP : Antitone P)

theorem towGt : SubmoduleSystemRelSubRelMapData_2 (linearIndependentEqInl hP) fun S T => lengthInProof M (tow hP S) (tow hP T) where
  relEqZero h := valueEqZero_527 fun q => ⟨q, towBound hP h q⟩
  hRelIdentity S T := by
    have hS := (towInProof hP S).anti
    rw [funext (towIdentity_3 hP S T)]
    exact keyFinBoundEq hS hS fun q q' h => M.relIdentity_3 (by rw [← inf_assoc, inf_eq_left.2 (hS h)])
  rel_add hCB hBA := addIdentity_181 (towInProof hP _).anti (towInProof hP _).anti (towInProof hP _).anti
    (towBound hP hCB) (towBound hP hBA)
  rel_map t S T := by
    have hS := (towInProof hP S).anti
    have hT := (towInProof hP T).anti
    rw [funext (towIdentity_4 hP t S T), funext (towIdentity_2 hP t T)]
    refine (keyFinBoundEq hS (fun _ _ h => sup_le_sup (SubmoduleSystem.Sub.monoIdentity t (hS h)) (hT h))
      fun q q' h => ?_).symm
    rw [← M.rel_map, M.relIdentity, ← M.relIdentity_9 (hT h), sup_comm]

variable (M P) in
structure InlCondition where
  N : CompleteMeasuredSubmoduleSystem.{u} R
  lim : ∀ {ι : Type} [Fintype ι], (ℕ → M.toSubmoduleSystem.Sub ι) → N.toSubmoduleSystem.Sub ι
  rel : ∀ {ι} [Fintype ι] {A B : ℕ → M.toSubmoduleSystem.Sub ι}, Antitone A → Antitone B →
    N.rel (lim A) (lim B) = lengthInProof M A fun q => B q ⊔ (P q).pow ι
  bot : ∀ ι [Fintype ι], lim (fun _ => (⊥ : M.toSubmoduleSystem.Sub ι)) = ⊥
  sup : ∀ {ι} [Fintype ι] {A B : ℕ → M.toSubmoduleSystem.Sub ι}, Antitone A → Antitone B →
    lim (fun q => A q ⊔ B q) = lim A ⊔ lim B
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {A : ℕ → M.toSubmoduleSystem.Sub ι}, Antitone A →
    lim (fun q => (A q).map t) = (lim A).map t
  inf : ∀ {ι} [Fintype ι] {A B : ℕ → M.toSubmoduleSystem.Sub ι}, SubAntiAntitoneTowData P A → SubAntiAntitoneTowData P B →
    lim (fun q => A q ⊓ B q) = lim A ⊓ lim B
  comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {B : ℕ → M.toSubmoduleSystem.Sub κ}, SubAntiAntitoneTowData P B →
    lim (fun q => (B q).comap t) = (lim B).comap t

open Classical in
def mk' (A : ℕ → M.toSubmoduleSystem.Sub ι) : (linearIndependentEqInl hP).Sub ι := if h : Antitone A then mk hP A h else ⊥

theorem isLocalizationEqAeval (hA : Antitone A) : (mk' hP A).1 = submoduleInProof_217 P A := by
  simp only [mk', hA, dite_true]
  rfl

omit [Fintype κ] in
private theorem mkEqS {S : (linearIndependentEqInl hP).Sub ι} (hA : Antitone A) (h : submoduleInProof_217 P A = S.1) : mk' hP A = S :=
  Subtype.ext ((isLocalizationEqAeval hP hA).trans h)

include hP in
theorem idealBound_2 : Nonempty (InlCondition M P) := by
  obtain ⟨N, φ, hφ⟩ := (MeasuredSubmoduleSystem.subringLinearMap (linearIndependentEqInl hP) _ (towGt hP)).algebraicIndependentLeCard
  refine ⟨⟨N, fun A => φ.app _ (mk' hP A), ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro ι _ A B hA hB
    rw [hφ]
    show lengthInProof M (tow hP (mk' hP A)) (tow hP (mk' hP B)) = _
    rw [funext (towIdentity hP (isLocalizationEqAeval hP hA).symm), funext (towIdentity hP (isLocalizationEqAeval hP hB).symm)]
    refine keyFinBoundEq (supLeSupSpanBoundGt hP hA).anti hA fun q q' h => ?_
    rw [sup_comm (A q'), M.relIdentity_9 ((SubmoduleSystem.Sub.spanBound_2 (hP h)).trans le_sup_right)]
  · intro ι _
    rw [mkEqS (S := ⊥) hP antitone_const (submoduleEqBot P), BotHomClass.map_bot]
  · intro ι _ A B hA hB
    rw [mkEqS (S := mk' hP A ⊔ mk' hP B) hP (show Antitone fun q => A q ⊔ B q from hA.sup hB)
      (by rw [submoduleIdentity_72, ← isLocalizationEqAeval hP hA, ← isLocalizationEqAeval hP hB]; rfl), SupHomClass.map_sup]
  · intro ι κ _ _ t A hA
    rw [mkEqS (S := (mk' hP A).map t) hP (fun _ _ h => SubmoduleSystem.Sub.monoIdentity t (hA h))
      (by rw [submoduleIdentity_63, ← isLocalizationEqAeval hP hA]; rfl), φ.app_map]
  · intro ι _ A B hA hB
    rw [mkEqS (S := mk' hP A ⊓ mk' hP B) hP (hA.degreeOfLeN hB).anti
      (by rw [submoduleIdentity_62 hA hB, ← isLocalizationEqAeval hP hA.anti, ← isLocalizationEqAeval hP hB.anti]; rfl), InfHomClass.map_inf]
  · intro ι κ _ _ t B hB
    rw [mkEqS (S := (mk' hP B).comap t) hP (hB.comapSubmodule t).anti
      (by rw [submoduleIdentity_56 t hB, ← isLocalizationEqAeval hP hB.anti]; rfl), φ.app_comap]

namespace InlCondition
variable (r : InlCondition M P)

theorem limBound (hA : Antitone A) (hB : Antitone B)
    (h : ∀ q, Tendsto (fun q' => M.rel (A q') (B q ⊔ (P q).pow ι)) atTop (𝓝 0)) : r.lim A ≤ r.lim B :=
  r.N.strict <| (r.rel hA hB).trans <|
    nonpos_iff_eq_zero.1 (iSup_le fun q => ge_of_tendsto' (h q) fun q' => iInf_le _ q')

theorem tendstoGtRel_5 (hA : Antitone A) (hB : Antitone B) (h : r.lim A ≤ r.lim B) (q : ℕ) :
    Tendsto (fun q' => M.rel (A q') (B q ⊔ (P q).pow ι)) atTop (𝓝 0) := by
  rw [← ENNReal.iSup_eq_zero.1 ((r.rel hA hB).symm.trans (r.N.rel_eq_zero_of_le h)) q]
  exact tendsto_atTop_iInf fun _ _ h => M.relBound_3 (hA h) _

theorem limBound_2 (hA : Antitone A) (hB : Antitone B) (h : ∀ q, ∃ q', A q' ≤ B q ⊔ (P q).pow ι) :
    r.lim A ≤ r.lim B := r.N.strict ((r.rel hA hB).trans (valueEqZero_527 h))

theorem mono (hA : Antitone A) (hB : Antitone B) (h : ∀ q, A q ≤ B q) : r.lim A ≤ r.lim B :=
  r.limBound_2 hA hB fun q => ⟨q, (h q).trans le_sup_left⟩

theorem limIdentity_9 (hA : Antitone A) (hB : Antitone B) (n : ℕ) (h : ∀ q, n ≤ q → A q = B q) :
    r.lim A = r.lim B :=
  le_antisymm (r.limBound_2 hA hB fun q => ⟨max n q, ((h _ (le_max_left n q)).le.trans
      (hB (le_max_right n q))).trans le_sup_left⟩)
    (r.limBound_2 hB hA fun q => ⟨max n q, ((h _ (le_max_left n q)).ge.trans
      (hA (le_max_right n q))).trans le_sup_left⟩)

include hP in
theorem limIdentity_3 (hA : Antitone A) : r.lim (fun q => A q ⊔ (P q).pow ι) = r.lim A :=
  le_antisymm (r.limBound_2 (supLeSupSpanBoundGt hP hA).anti hA fun q => ⟨q, le_rfl⟩)
    (r.mono hA (supLeSupSpanBoundGt hP hA).anti fun _ => le_sup_left)
end InlCondition

end ArithmeticProofFramework.DepCondition
