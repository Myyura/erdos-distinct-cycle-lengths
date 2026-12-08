module
public import DistinctCycleLengths.V2K14CertifiedLedger
public import DistinctCycleLengths.V2MaskSums

/-! Look up an original moving row in the checked numerical ledger using
the same source index as the graph data. -/
@[expose] public section
namespace DistinctCycleLengths.V2K14.Ledger
open V2MaskGraph V2K14Fixed

def reference (i : ℕ) : Option Totals :=
  if i < 128 then ledgerRows0[i]? else
  if i-128 < 128 then ledgerRows1[i-128]? else
  if i-256 < 128 then ledgerRows2[i-256]? else
  if i-384 < 128 then ledgerRows3[i-384]? else
  if i-512 < 128 then ledgerRows4[i-512]? else
  if i-640 < 128 then ledgerRows5[i-640]? else
  if i-768 < 128 then ledgerRows6[i-768]? else
  if i-896 < 128 then ledgerRows7[i-896]? else
  if i-1024 < 128 then ledgerRows8[i-1024]? else
  if i-1152 < 128 then ledgerRows9[i-1152]? else
  if i-1280 < 128 then ledgerRows10[i-1280]? else
  if i-1408 < 128 then ledgerRows11[i-1408]? else
  if i-1536 < 128 then ledgerRows12[i-1536]? else
  if i-1664 < 128 then ledgerRows13[i-1664]? else
  if i-1792 < 128 then ledgerRows14[i-1792]? else
  if i-1920 < 128 then ledgerRows15[i-1920]? else
  if i-2048 < 128 then ledgerRows16[i-2048]? else
  if i-2176 < 128 then ledgerRows17[i-2176]? else
  if i-2304 < 128 then ledgerRows18[i-2304]? else
  if i-2432 < 128 then ledgerRows19[i-2432]? else
  if i-2560 < 128 then ledgerRows20[i-2560]? else
  if i-2688 < 128 then ledgerRows21[i-2688]? else
  if i-2816 < 128 then ledgerRows22[i-2816]? else
  if i-2944 < 128 then ledgerRows23[i-2944]? else
  ledgerRows24[i-3072]?

theorem reference_eq (i : ℕ) : reference i = rows[i]? := by
  norm_num [reference,rows,List.getElem?_append,Nat.sub_sub,countRows0,countRows1,countRows2,countRows3,countRows4,countRows5,countRows6,countRows7,countRows8,countRows9,countRows10,countRows11,countRows12,countRows13,countRows14,countRows15,countRows16,countRows17,countRows18,countRows19,countRows20,countRows21,countRows22,countRows23]

def roleMatches (p : AffineRow × Spectrum.Verified) : Bool :=
  (reference p.1.sourceIndex).map Totals.roles == some p.2.data.masks.length

theorem actual_roles {p : AffineRow × Spectrum.Verified} (aligned : Spectrum.aligned p.1 p.2)
    (same : roleMatches p) :
    (rows[p.1.sourceIndex]?).map Totals.roles = some (Mesh.cycles p.1.graph).card := by
  rw [← reference_eq, count_cycles aligned]
  exact beq_iff_eq.mp same

end DistinctCycleLengths.V2K14.Ledger
