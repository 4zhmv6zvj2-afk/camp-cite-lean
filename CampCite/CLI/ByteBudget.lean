import CampCite.Export.WireDispatch
import CampCite.CLI.BudgetCore
import CampCite.CLI.BudgetCTR13
import CampCite.CLI.BudgetAPA7
import CampCite.CLI.BudgetHarvardAU
import CampCite.CLI.BudgetIEEE
import CampCite.CLI.BudgetVancouver
import CampCite.CLI.BudgetMLA9
import CampCite.CLI.BudgetChicago18

namespace CampCite.CLI

open CampCite.Export

def exceedsEstimatedOutput (req : StyleRequest) (maxEstBytes : Nat) : Bool :=
  match req with
  | .ctr13 doc =>
    let bibBytes := doc.records.foldl (fun acc r => acc + ctrRecordBibJsonBytes r) 0
    exceedsEstimatedOutputPairs (doc.records.map fun r => (r.id, ctrRecordInTextJsonBytes r))
      bibBytes doc.clusters maxEstBytes
  | .apa7 doc =>
    let bibBytes := doc.records.foldl (fun acc r => acc + apaRecordBibJsonBytes r) 0
    exceedsEstimatedOutputPairs (doc.records.map fun r => (r.id, apaRecordInTextJsonBytes r))
      bibBytes doc.clusters maxEstBytes
  | .harvardAU doc =>
    let bibBytes := doc.records.foldl (fun acc r => acc + harvardAURecordBibJsonBytes r) 0
    exceedsEstimatedOutputPairs (doc.records.map fun r => (r.id, harvardAURecordInTextJsonBytes r))
      bibBytes doc.clusters maxEstBytes
  | .ieee doc =>
    let bibBytes := doc.records.foldl (fun acc r => acc + ieeeRecordBibJsonBytes r) 0
    exceedsEstimatedOutputPairs (doc.records.map fun r => (r.id, ieeeRecordInTextJsonBytes r))
      bibBytes doc.clusters maxEstBytes true
  | .vancouver doc =>
    let bibBytes := doc.records.foldl (fun acc r => acc + vancouverRecordBibJsonBytes r) 0
    exceedsEstimatedOutputPairs (doc.records.map fun r => (r.id, vancouverRecordInTextJsonBytes r))
      bibBytes doc.clusters maxEstBytes true
  | .mla9 doc =>
    let bibBytes := doc.records.foldl (fun acc r => acc + mla9RecordBibJsonBytes r) 0
    exceedsEstimatedOutputPairs (doc.records.map fun r => (r.id, mla9RecordInTextJsonBytes r))
      bibBytes doc.clusters maxEstBytes
  | .chicago18 doc =>
    exceedsEstimatedOutputChicago18 doc maxEstBytes

end CampCite.CLI
