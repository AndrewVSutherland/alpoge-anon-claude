module
public import P.Framework.SubmoduleSystems.L2Filtrations.MemLpGtMeasure

@[expose] public section

open MeasureTheory Set
noncomputable section
namespace ArithmeticProofFramework.RenamingLeBotIffTheory

structure AntiAntitoneIocPfData (E : ℝ) (e : ℝ → ℝ) : Prop where
  anti : Antitone e
  left : ∀ t, ∃ ε > 0, ∀ s ∈ Ioc (t - ε) t, e s = e t
  low : ∃ a, ∀ t ≤ a, e t = E
  high : ∃ b, ∀ t, b ≤ t → e t = 0

def sSupInProof_3 (e : ℝ → ℝ) (h : ℝ) : ℝ := sSup {t | h ≤ e t}

theorem sSupEqA {e : ℝ → ℝ} {h a : ℝ} (ha : ∀ t, h ≤ e t ↔ t ≤ a) : sSupInProof_3 e h = a := by
  rw [sSupInProof_3, show {t | h ≤ e t} = Iic a from Set.ext ha, csSup_Iic]

namespace AntiAntitoneIocPfData
variable {E F G : ℝ} {e e' f f' g g' : ℝ → ℝ}

theorem le (p : AntiAntitoneIocPfData E e) (t : ℝ) : e t ≤ E :=
  p.low.elim fun a ha => (p.anti (min_le_left t a)).trans_eq (ha _ (min_le_right t a))

theorem valueNonneg_3 (p : AntiAntitoneIocPfData E e) (t : ℝ) : 0 ≤ e t :=
  p.high.elim fun b hb => (hb _ (le_max_right t b)).symm.le.trans (p.anti (le_max_left t b))

theorem eNonneg_2 (p : AntiAntitoneIocPfData E e) : 0 ≤ E :=
  p.low.elim fun a ha => (p.valueNonneg_3 a).trans_eq (ha a le_rfl)

theorem sSupIff (p : AntiAntitoneIocPfData E e) {h : ℝ} (hh : h ∈ Ioc 0 E) (t : ℝ) : t ≤ sSupInProof_3 e h ↔ h ≤ e t := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := And.intro p.low p.high
  have ne : {s | h ≤ e s}.Nonempty := ⟨a, hh.2.trans_eq (ha a le_rfl).symm⟩
  have bdd : BddAbove {s | h ≤ e s} :=
    ⟨b, fun s (hs : h ≤ e s) => not_lt.1 fun hbs => by linarith [hb s hbs.le, hh.1]⟩
  have mem : h ≤ e (sSupInProof_3 e h) := by
    obtain ⟨ε, hε, hc⟩ := p.left (sSupInProof_3 e h)
    obtain ⟨s, hs, lt⟩ := exists_lt_of_lt_csSup ne (sub_lt_self (sSupInProof_3 e h) hε)
    exact (hc s ⟨lt, le_csSup bdd hs⟩) ▸ hs
  exact ⟨fun ht => mem.trans (p.anti ht), fun ht => le_csSup bdd ht⟩

theorem antitoneOnSSup (p : AntiAntitoneIocPfData E e) : AntitoneOn (sSupInProof_3 e) (Ioc 0 E) := fun _ hh _ hh' le =>
  (p.sSupIff hh _).2 (le.trans ((p.sSupIff hh' _).1 le_rfl))

theorem aEMeasurableSSup (p : AntiAntitoneIocPfData E e) : AEMeasurable (sSupInProof_3 e) (volume.restrict (Ioc 0 E)) :=
  aemeasurable_restrict_of_antitoneOn measurableSet_Ioc p.antitoneOnSSup

theorem ptsLeEval (p : AntiAntitoneIocPfData E e) : ∃ C, ∀ h ∈ Ioc 0 E, |sSupInProof_3 e h| ≤ C := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := And.intro p.low p.high
  refine ⟨max |a| |b|, fun h hh => abs_le.2 ⟨?_, ?_⟩⟩
  · linarith [(p.sSupIff hh a).2 (hh.2.trans_eq (ha a le_rfl).symm), neg_abs_le a, le_max_left |a| |b|]
  · have : sSupInProof_3 e h < b := not_le.1 fun hbq => by linarith [hb _ hbq, hh.1, (p.sSupIff hh _).1 le_rfl]
    linarith [le_abs_self b, le_max_right |a| |b|]

theorem integrableOnGtSSup (p : AntiAntitoneIocPfData E e) (p' : AntiAntitoneIocPfData E e') :
    IntegrableOn (fun h => sSupInProof_3 e h * sSupInProof_3 e' h) (Ioc 0 E) := by
  obtain ⟨⟨C, hC⟩, ⟨C', hC'⟩⟩ := And.intro p.ptsLeEval p'.ptsLeEval
  refine Integrable.of_bound (p.aEMeasurableSSup.mul p'.aEMeasurableSSup).aestronglyMeasurable (C * C')
    ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun h hh => ?_))
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hC h hh) (hC' h hh) (abs_nonneg _) ((abs_nonneg _).trans (hC h hh))

theorem intervalIntegrableGtSSup (p : AntiAntitoneIocPfData E e) (p' : AntiAntitoneIocPfData E e') :
    IntervalIntegrable (fun h => sSupInProof_3 e h * sSupInProof_3 e' h) volume 0 E :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le p.eNonneg_2).2 (p.integrableOnGtSSup p')

def castGtNeSec (E : ℝ) (e e' : ℝ → ℝ) : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioc 0 E)).map fun h => (sSupInProof_3 e h, sSupInProof_3 e' h)

instance : IsFiniteMeasure (castGtNeSec E e e') := by unfold castGtNeSec; infer_instance
private theorem aEMeasurableGtVolume (p : AntiAntitoneIocPfData E e) (p' : AntiAntitoneIocPfData E e') :
    AEMeasurable (fun h => (sSupInProof_3 e h, sSupInProof_3 e' h)) (volume.restrict (Ioc 0 E)) :=
  p.aEMeasurableSSup.prodMk p'.aEMeasurableSSup

theorem realEqMin (p : AntiAntitoneIocPfData E e) (p' : AntiAntitoneIocPfData E e') (s t : ℝ) :
    (castGtNeSec E e e').real (Ici s ×ˢ Ici t) = min (e s) (e' t) := by
  have hsetImpl : (fun h => (sSupInProof_3 e h, sSupInProof_3 e' h)) ⁻¹' (Ici s ×ˢ Ici t) ∩ Ioc 0 E = Ioc 0 (min (e s) (e' t)) := by
    ext h
    simp only [mem_inter_iff, mem_preimage, mem_prod, mem_Ici, mem_Ioc, le_min_iff]
    exact ⟨fun ⟨⟨hs, ht⟩, h0, hE⟩ =>
        ⟨h0, (p.sSupIff ⟨h0, hE⟩ s).1 hs, (p'.sSupIff ⟨h0, hE⟩ t).1 ht⟩,
      fun ⟨h0, hs, ht⟩ => have hE := hs.trans (p.le s)
        ⟨⟨(p.sSupIff ⟨h0, hE⟩ s).2 hs, (p'.sSupIff ⟨h0, hE⟩ t).2 ht⟩, h0, hE⟩⟩
  rw [castGtNeSec, measureReal_def, Measure.map_apply_of_aemeasurable (aEMeasurableGtVolume p p')
    (measurableSet_Ici.prod measurableSet_Ici), Measure.restrict_apply' measurableSet_Ioc, hsetImpl,
    Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal (le_min (p.valueNonneg_3 s) (p'.valueNonneg_3 t))]

theorem integrableIff (p : AntiAntitoneIocPfData E e) (p' : AntiAntitoneIocPfData E e') :
    Integrable (fun z : ℝ × ℝ => z.1 * z.2) (castGtNeSec E e e') :=
  (integrable_map_measure (by fun_prop : Continuous fun z : ℝ × ℝ => z.1 * z.2).aestronglyMeasurable
    (aEMeasurableGtVolume p p')).2 (p.integrableOnGtSSup p')

theorem integralEqSSup (p : AntiAntitoneIocPfData E e) (p' : AntiAntitoneIocPfData E e') :
    ∫ z, z.1 * z.2 ∂castGtNeSec E e e' = ∫ h in (0 : ℝ)..E, sSupInProof_3 e h * sSupInProof_3 e' h := by
  rw [castGtNeSec, integral_map (aEMeasurableGtVolume p p')
    (by fun_prop : Continuous fun z : ℝ × ℝ => z.1 * z.2).aestronglyMeasurable,
    intervalIntegral.integral_of_le p.eNonneg_2]

theorem sSupIdentity_5 (valuationLtOne_3 : AntiAntitoneIocPfData E e) (pe' : AntiAntitoneIocPfData E e') (pf : AntiAntitoneIocPfData F f) (pf' : AntiAntitoneIocPfData F f')
    (subringInProof_22 : AntiAntitoneIocPfData G g) (pfInProof : AntiAntitoneIocPfData G g') (h : ∀ s t, min (g s) (g' t) = min (e s) (e' t) + min (f s) (f' t)) :
    ∫ h in (0 : ℝ)..G, sSupInProof_3 g h * sSupInProof_3 g' h =
      (∫ h in (0 : ℝ)..E, sSupInProof_3 e h * sSupInProof_3 e' h) + ∫ h in (0 : ℝ)..F, sSupInProof_3 f h * sSupInProof_3 f' h := by
  have hl : castGtNeSec G g g' = castGtNeSec E e e' + castGtNeSec F f f' := L2Filtration.genMeasurableSpaceEq fun s t => by
    rw [measureReal_add_apply, subringInProof_22.realEqMin pfInProof, valuationLtOne_3.realEqMin pe', pf.realEqMin pf', h]
  rw [← subringInProof_22.integralEqSSup pfInProof, ← valuationLtOne_3.integralEqSSup pe', ← pf.integralEqSSup pf', hl,
    integral_add_measure (valuationLtOne_3.integrableIff pe') (pf.integrableIff pf')]

theorem sSupIdentity_6 (valuationLtOne_3 : AntiAntitoneIocPfData E e) (pf : AntiAntitoneIocPfData F f) (subringInProof_22 : AntiAntitoneIocPfData G g) (h : ∀ t, g t = e t + f t) :
    ∫ h in (0 : ℝ)..G, sSupInProof_3 g h * sSupInProof_3 g h =
      (∫ h in (0 : ℝ)..E, sSupInProof_3 e h * sSupInProof_3 e h) + ∫ h in (0 : ℝ)..F, sSupInProof_3 f h * sSupInProof_3 f h :=
  sSupIdentity_5 valuationLtOne_3 valuationLtOne_3 pf pf subringInProof_22 subringInProof_22 fun s t => by
    rcases le_total s t with st | st
    · rw [min_eq_right (subringInProof_22.anti st), min_eq_right (valuationLtOne_3.anti st), min_eq_right (pf.anti st), h]
    · rw [min_eq_left (subringInProof_22.anti st), min_eq_left (valuationLtOne_3.anti st), min_eq_left (pf.anti st), h]

theorem intervalIntegralIntegralOfLeLe (p : AntiAntitoneIocPfData E e) (h : ∫ h in (0 : ℝ)..E, sSupInProof_3 e h * sSupInProof_3 e h = 0) :
    (∀ t, 0 < t → e t = 0) ∧ ∀ t ≤ 0, e t = E := by
  rw [intervalIntegral.integral_of_le p.eNonneg_2,
    integral_eq_zero_iff_of_nonneg (fun x => mul_self_nonneg _) (p.integrableOnGtSSup p)] at h
  have h := (ae_restrict_iff' measurableSet_Ioc).1 h
  have key : ∀ c d, 0 ≤ c → c < d → d ≤ E → ∃ x ∈ Ioc c d, sSupInProof_3 e x = 0 := fun c d hc hcd hd => by
    by_contra! hNeInProof
    refine (ENNReal.ofReal_pos.2 (sub_pos.2 hcd)).ne' ((Real.volume_Ioc (a := c) (b := d)).symm.trans <|
      measure_mono_null (fun x hx => ?_) (ae_iff.1 h))
    simp only [mem_ofPred_eq, Pi.zero_apply, mul_self_eq_zero, not_imp]
    exact ⟨⟨hc.trans_lt hx.1, hx.2.trans hd⟩, hNeInProof x hx⟩
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · by_contra hNeInProof
    obtain ⟨x, hx, hq⟩ := key 0 (e t) le_rfl ((p.valueNonneg_3 t).lt_of_ne' hNeInProof) (p.le t)
    linarith [(p.sSupIff ⟨hx.1, hx.2.trans (p.le t)⟩ t).2 hx.2]
  · by_contra hNeInProof
    obtain ⟨x, hx, hq⟩ := key (e t) E (p.valueNonneg_3 t) ((p.le t).lt_of_ne hNeInProof) le_rfl
    linarith [not_le.1 ((p.sSupIff ⟨(p.valueNonneg_3 t).trans_lt hx.1, hx.2⟩ t).not.2 (not_le.2 hx.1))]

theorem sSupIdentity (p : AntiAntitoneIocPfData E e) (p' : AntiAntitoneIocPfData E e') (c : ℝ) :
    ∫ h in (0 : ℝ)..E, (c * sSupInProof_3 e h - sSupInProof_3 e' h) ^ 2 = c ^ 2 * (∫ h in (0 : ℝ)..E, sSupInProof_3 e h * sSupInProof_3 e h) +
      (∫ h in (0 : ℝ)..E, sSupInProof_3 e' h * sSupInProof_3 e' h) - 2 * c * ∫ h in (0 : ℝ)..E, sSupInProof_3 e h * sSupInProof_3 e' h := by
  have hq : (fun h => (c * sSupInProof_3 e h - sSupInProof_3 e' h) ^ 2) = fun h =>
      c ^ 2 * (sSupInProof_3 e h * sSupInProof_3 e h) + sSupInProof_3 e' h * sSupInProof_3 e' h - 2 * c * (sSupInProof_3 e h * sSupInProof_3 e' h) := by
    funext h
    ring
  have i1Impl := (p.intervalIntegrableGtSSup p).const_mul (c ^ 2)
  rw [hq, intervalIntegral.integral_sub (i1Impl.add (p'.intervalIntegrableGtSSup p'))
    ((p.intervalIntegrableGtSSup p').const_mul _), intervalIntegral.integral_add i1Impl (p'.intervalIntegrableGtSSup p'),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

theorem sSupBound_8 (p : AntiAntitoneIocPfData E e) (p' : AntiAntitoneIocPfData E e') :
    (∫ h in (0 : ℝ)..E, sSupInProof_3 e h * sSupInProof_3 e' h) ^ 2 ≤
      (∫ h in (0 : ℝ)..E, sSupInProof_3 e h * sSupInProof_3 e h) * ∫ h in (0 : ℝ)..E, sSupInProof_3 e' h * sSupInProof_3 e' h := by
  have hd := discrim_le_zero (K := ℝ) (a := ∫ h in (0 : ℝ)..E, sSupInProof_3 e h * sSupInProof_3 e h)
    (b := -2 * ∫ h in (0 : ℝ)..E, sSupInProof_3 e h * sSupInProof_3 e' h) (c := ∫ h in (0 : ℝ)..E, sSupInProof_3 e' h * sSupInProof_3 e' h)
    fun c => by
      have := intervalIntegral.integral_nonneg (μ := volume) p.eNonneg_2
        fun h _ => sq_nonneg (c * sSupInProof_3 e h - sSupInProof_3 e' h)
      rw [p.sSupIdentity p' c] at this
      nlinarith [this]
  rw [discrim] at hd
  nlinarith [hd]

end AntiAntitoneIocPfData
end ArithmeticProofFramework.RenamingLeBotIffTheory
