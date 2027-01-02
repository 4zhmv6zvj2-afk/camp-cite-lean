import CampCite.Core
import CampCite.Vancouver.Section
import CampCite.Vancouver.FormatText
import CampCite.Vancouver.FormatCommon
import CampCite.Vancouver.InText_Numbering
import CampCite.Vancouver.Sections.Ch01_Journals
import CampCite.Vancouver.Sections.Ch02_Books
import CampCite.Vancouver.Sections.Ch03_Conferences
import CampCite.Vancouver.Sections.Ch04_Reports
import CampCite.Vancouver.Sections.Ch05_Theses
import CampCite.Vancouver.Sections.Ch07_Patents
import CampCite.Vancouver.Sections.Ch08_Newspapers
import CampCite.Vancouver.Sections.Ch09_Maps
import CampCite.Vancouver.Sections.Ch10_Legal
import CampCite.Vancouver.Sections.Ch11_Forthcoming
import CampCite.Vancouver.Sections.Ch12_MeetingPapers
import CampCite.Vancouver.Sections.Ch13_PersonalComm
import CampCite.Vancouver.Sections.Ch14_Preprints
import CampCite.Vancouver.Sections.Ch15_Audiovisual
import CampCite.Vancouver.Sections.Ch18_ElectronicDisk
import CampCite.Vancouver.Sections.Ch22_OnlineBooks
import CampCite.Vancouver.Sections.Ch23_OnlineJournals
import CampCite.Vancouver.Sections.Ch24_DatasetsSoftware
import CampCite.Vancouver.Sections.Ch25_Websites
import CampCite.Vancouver.Sections.Ch26_BlogsEmail

namespace CampCite.Vancouver

open CampCite.Core
open CampCite.Vancouver.FormatText
open CampCite.Vancouver.FormatCommon

def formatReferenceText (r : VancouverRecord) : CleanText :=
  if r.vancouverSection.isRefused then CleanText.empty
  else
    let nr := FormatNormalize.normalizeRecord r
    match nr.vancouverSection with
    | .ch01_journal => Sections.Ch01_Journals.formatJournal nr
    | .ch02_book => Sections.Ch02_Books.formatBook nr
    | .ch02_book_chapter => Sections.Ch02_Books.formatBookChapter nr
    | .ch02_edited_book => Sections.Ch02_Books.formatEditedBook nr
    | .ch03_conference_proceedings => Sections.Ch03_Conferences.formatConferenceProceedings nr
    | .ch03_conference_paper => Sections.Ch03_Conferences.formatConferencePaper nr
    | .ch04_report => Sections.Ch04_Reports.formatReport nr
    | .ch05_thesis => Sections.Ch05_Theses.formatThesis nr
    | .ch07_patent => Sections.Ch07_Patents.formatPatent nr
    | .ch08_newspaper => Sections.Ch08_Newspapers.formatNewspaper nr
    | .ch09_map => Sections.Ch09_Maps.formatMap nr
    | .ch10_legal => Sections.Ch10_Legal.formatLegal nr
    | .ch11_forthcoming => Sections.Ch11_Forthcoming.formatForthcoming nr
    | .ch12_meeting_paper => Sections.Ch12_MeetingPapers.formatMeetingPaper nr
    | .ch13_personal_comm => Sections.Ch13_PersonalComm.formatPersonalComm nr
    | .ch14_preprint => Sections.Ch14_Preprints.formatPreprint nr
    | .ch15_audiovisual => Sections.Ch15_Audiovisual.formatAudiovisual nr
    | .ch18_electronic_disk => Sections.Ch18_ElectronicDisk.formatElectronicDisk nr
    | .ch22_online_book => Sections.Ch22_OnlineBooks.formatOnlineBook nr
    | .ch22_online_book_chapter => Sections.Ch22_OnlineBooks.formatOnlineBookChapter nr
    | .ch23_online_journal => Sections.Ch23_OnlineJournals.formatOnlineJournal nr
    | .ch24_dataset => Sections.Ch24_DatasetsSoftware.formatDataset nr
    | .ch24_software => Sections.Ch24_DatasetsSoftware.formatSoftware nr
    | .ch25_website => Sections.Ch25_Websites.formatWebsite nr
    | .ch25_website_part => Sections.Ch25_Websites.formatWebsitePart nr
    | .ch26_blog => Sections.Ch26_BlogsEmail.formatBlog nr
    | .ch26_email_list => Sections.Ch26_BlogsEmail.formatEmailList nr
    | .explicitlyUnsupported _ => CleanText.empty

def prefixNumText (num : Nat) : CleanText :=
  concatCleanLinear [CleanText.ofNat num, ct ". "]

def renderNumberedReference (num : Nat) (r : VancouverRecord) : StyledText :=
  let body := formatReferenceText r
  if body.isEmpty then []
  else renderPlainText (CleanText.append (prefixNumText num) body)

def renderBibliographyWithIndex (idx : VancouverDocIndex) : List RenderedEntry :=
  idx.orderedBibliography.map fun (num, r) =>
    { recordId := r.id, content := renderNumberedReference num r }

end CampCite.Vancouver
