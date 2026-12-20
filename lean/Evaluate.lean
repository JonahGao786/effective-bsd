import EffectiveBSD.Residues

open EffectiveBSD in
#eval show IO Unit from do
  for n in [0:1000] do
    let r := squarefreePart n
    IO.println s!"{n},{r},{squareScale n},{tunnellA n},{tunnellB n},{tunnellC n},{tunnellD n},{tunnellCoefficient r},{tunnellDecision n}"

open EffectiveBSD in
#eval show IO Unit from do
  for n in [0:51] do
    let r := squarefreePart n
    if 0 < r then
      let s := if r % 2 = 1 then signedThetaSum 2 1 8 r else signedThetaSum 8 2 16 r
      unless s = 2 * tunnellCoefficient r do
        throw (IO.userError s!"signed disagreement for {n}")
      let t := if r % 2 = 1 then thetaCoefficient 2 r else thetaCoefficient 4 (r / 2)
      unless t = tunnellCoefficient r do
        throw (IO.userError s!"theta coefficient disagreement for {n}")
