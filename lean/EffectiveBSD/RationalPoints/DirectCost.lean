/-
Copyright (c) 2026 MINGZE GAO. Released under the Apache 2.0 license.
-/
import EffectiveBSD.RationalPoints.DirectGeometry

/-! Primitive recursion of the exact coefficient bound via signed codes. -/

namespace EffectiveBSD.RationalPoints.Torsion.Direct

open GoodEuler

private def PZ (f : Model → ℤ) : Prop :=
  ∃ g : Model → ZCode, Primrec g ∧ ∀ m, ZCode.val (g m) = f m

namespace PZ

variable {f g : Model → ℤ}

private theorem const (z : ℤ) : PZ fun _ => z := by
  refine ⟨fun _ => (z.toNat, (-z).toNat), .const _, fun _ => ?_⟩
  unfold ZCode.val
  dsimp only
  omega

private theorem neg (hf : PZ f) : PZ fun m => -f m := by
  obtain ⟨u,hu,he⟩ := hf
  exact ⟨fun m => ZCode.neg (u m), ZCode.prim_neg.comp hu, fun m => by simp [he]⟩

private theorem add (hf : PZ f) (hg : PZ g) : PZ fun m => f m + g m := by
  obtain ⟨u,hu,he⟩ := hf
  obtain ⟨v,hv,he'⟩ := hg
  exact ⟨fun m => ZCode.add (u m) (v m), ZCode.prim_add.comp hu hv, fun m => by simp [he,he']⟩

private theorem sub (hf : PZ f) (hg : PZ g) : PZ fun m => f m - g m := by
  obtain ⟨u,hu,he⟩ := hf
  obtain ⟨v,hv,he'⟩ := hg
  exact ⟨fun m => ZCode.sub (u m) (v m), ZCode.prim_sub.comp hu hv, fun m => by simp [he,he']⟩

private theorem mul (hf : PZ f) (hg : PZ g) : PZ fun m => f m * g m := by
  obtain ⟨u,hu,he⟩ := hf
  obtain ⟨v,hv,he'⟩ := hg
  exact ⟨fun m => ZCode.mul (u m) (v m), ZCode.prim_mul.comp hu hv, fun m => by simp [he,he']⟩

private theorem pow (n : ℕ) (hf : PZ f) : PZ fun m => f m ^ n := by
  induction n with
  | zero => simpa using const 1
  | succ n ih => simpa only [pow_succ] using ih.mul hf

private theorem natAbs (hf : PZ f) : Primrec fun m => (f m).natAbs := by
  obtain ⟨u,hu,he⟩ := hf
  exact (prim_magnitude.comp hu).of_eq fun m => by simp [magnitude,he]

private theorem p₂ : PZ fun m => (W m).b₂ :=
  ⟨_, ZModel.prim_b₂.comp prim_integralize, fun _ => ZModel.val_b₂ _⟩

private theorem p₄ : PZ fun m => (W m).b₄ :=
  ⟨_, ZModel.prim_b₄.comp prim_integralize, fun _ => ZModel.val_b₄ _⟩

private theorem p₆ : PZ fun m => (W m).b₆ :=
  ⟨_, ZModel.prim_b₆.comp prim_integralize, fun _ => ZModel.val_b₆ _⟩

private theorem p₈ : PZ fun m => (W m).b₈ :=
  ⟨_, ZModel.prim_b₈.comp prim_integralize, fun _ => ZModel.val_b₈ _⟩

private theorem pΔ : PZ fun m => (W m).Δ :=
  ⟨_, ZModel.prim_delta.comp prim_integralize, fun _ => ZModel.val_delta _⟩

end PZ

private theorem prim_mass {p : Model → Cubic}
    (ha : PZ fun m => (p m).a) (hb : PZ fun m => (p m).b)
    (hc : PZ fun m => (p m).c) (hd : PZ fun m => (p m).d) :
    Primrec fun m => (p m).mass :=
  Primrec.nat_add.comp (Primrec.nat_add.comp
    (Primrec.nat_add.comp ha.natAbs hb.natAbs) hc.natAbs) hd.natAbs

set_option maxHeartbeats 900000 in
theorem prim_cost : Primrec fun m => cost (W m) := by
  have hx : Primrec (fun m => (xleft (W m)).mass) := by
    apply prim_mass
    all_goals dsimp only [xleft]
    all_goals
      repeat' first
        | exact PZ.pΔ | exact PZ.p₂ | exact PZ.p₄ | exact PZ.p₆ | exact PZ.p₈
        | apply PZ.add | apply PZ.sub | apply PZ.mul | apply PZ.neg | apply PZ.pow
        | exact PZ.const _
  have hX : Primrec (fun m => (xright (W m)).mass) := by
    apply prim_mass
    all_goals dsimp only [xright]
    all_goals
      repeat' first
        | exact PZ.p₂ | exact PZ.p₄ | exact PZ.p₆ | exact PZ.p₈
        | apply PZ.add | apply PZ.sub | apply PZ.mul | apply PZ.neg | apply PZ.pow
        | exact PZ.const _
  have hz : Primrec (fun m => (zleft (W m)).mass) := by
    apply prim_mass
    all_goals dsimp only [zleft]
    all_goals
      repeat' first
        | exact PZ.p₂ | exact PZ.p₄ | apply PZ.sub | apply PZ.mul
        | apply PZ.neg | apply PZ.pow | exact PZ.const _
  have hZ : Primrec (fun m => (zright (W m)).mass) := by
    apply prim_mass
    all_goals dsimp only [zright]
    all_goals
      repeat' first
        | exact PZ.p₂ | exact PZ.p₄ | exact PZ.p₆ | apply PZ.sub
        | apply PZ.mul | apply PZ.neg | exact PZ.const _
  exact Primrec.nat_max.comp (Primrec.nat_add.comp hx hX) (Primrec.nat_add.comp hz hZ)

def limit (m : Model) : ℕ := cap (cost (W m))

theorem prim_limit : Primrec limit := prim_cap.comp prim_cost

theorem H_le {m : Model} [(curve m).IsElliptic] {P : Points m}
    (ht : ∃ n : ℕ, 0 < n ∧ n • P = 0) : H P ≤ limit m := le_cap (H_cube ht)

end EffectiveBSD.RationalPoints.Torsion.Direct
