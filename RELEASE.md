# Release and archival checklist

Follow these steps after the project owner's explicit public-release approval. The approved byline is **Yuki Fujita, Independent Researcher**. The planned release is **v1.0.0**, a preprint. [ORCID](https://orcid.org/0009-0006-0581-6828) · [License scope](LICENSING.md)

## 1. Prepare one Zenodo preprint deposit

1. Look for an existing version 1.0.0 draft or record before creating anything. Use a manual deposit for this version and keep the repository's Zenodo GitHub auto-deposit integration disabled. This avoids a duplicate deposit and keeps the MIT source archive separate from files deposited under CC BY 4.0.
2. Create a draft with **Publication / Preprint**, title *The worst covering density of a five-point subset of the integers*, version **1.0.0**, creator **Fujita, Yuki**, affiliation **Independent Researcher**, the approved ORCID, and license **CC BY 4.0**. Use the current [.zenodo.json](.zenodo.json) as a metadata reference. Set the publication date when the work is actually published. [Zenodo deposit form](https://help.zenodo.org/docs/deposit/create-new-upload/) · [Zenodo metadata fields](https://developers.zenodo.org/#deposit-metadata)
3. Reserve the **version DOI** for this draft before finalizing the files. Add its resolving link to the README and the LaTeX byline or a citation note, and set `preferred-citation.doi` in [CITATION.cff](CITATION.cff). Record the same version DOI in the release notes. If the **concept DOI** becomes available after publication, add it as a separate link to the series. Cite the version DOI for the exact v1.0.0 files. [Reserve a DOI](https://help.zenodo.org/docs/deposit/describe-records/reserve-doi/) · [Manage versions](https://help.zenodo.org/docs/deposit/manage-versions/)

## 2. Finalize the files and publish GitHub

1. Recheck the live independent Lean replay evidence and record its actual status. If complete, check the exit status, target, dependency scope, checker pin, and exact-target axiom audit before updating the paper. Review the literature, the public file inventory, and commit attribution metadata before changing visibility. Rebuild and inspect the PDF, regenerate the package checksums, and run the lightweight verification from a clean export.
2. Adopt the audited commit containing the reserved DOI and final files. In GitHub repository **Settings → General → Danger Zone → Change repository visibility**, select **Public**. Confirm the selected repository and visibility. [GitHub visibility instructions](https://docs.github.com/en/repositories/managing-your-repositorys-settings-and-features/managing-repository-settings/setting-repository-visibility)
3. Create the GitHub Release with tag `v1.0.0` at that exact commit. Attach the PDF, the evidence ZIP described below, and the full repository `evidence/SHA256SUMS`. The automatically generated GitHub source archive distributes the MIT code and Lean sources with the repository's file-level terms. [GitHub Release instructions](https://docs.github.com/en/repositories/releasing-projects-on-github/managing-releases-in-a-repository)

```sh
release_commit="$(git rev-parse 'v1.0.0^{commit}')"
git archive --format=zip --output=five-point-covering-v1.0.0-evidence.zip "$release_commit" -- \
  LICENSE-docs LICENSING.md PROOF.md STATEMENTS.md AI-DISCLOSURE.md \
  paper/five-point-covering.tex paper/references.tex paper/REFERENCES.md \
  certificates evidence lean/certificates/archive-manifest.json lean/certificates/packed
sha256sum paper/five-point-covering.pdf five-point-covering-v1.0.0-evidence.zip
```

Run the hash command from a checkout of the release commit. Save the two output lines for the versioned PDF and evidence ZIP in the release notes. The manifest inside the evidence ZIP describes the complete GitHub package.

## 3. Publish the Zenodo draft and record it in ORCID

1. Upload the released PDF and the CC BY 4.0 evidence ZIP to the same reserved Zenodo draft. Set the versioned GitHub Release as a related link. Confirm that the reserved version DOI, creator, affiliation, license, version, date, and asset checksums agree with the release, then publish that one record. Link the resulting record from GitHub. For a later version, use Zenodo's **New version** action on the existing record.
2. Check whether the version DOI already appears in the author's ORCID Works. If absent, sign in to the approved ORCID record, go to **Works → +Add → Add work with a DOI**, retrieve the registered version DOI, review the imported title, type, and date, select the approved visibility, and save one entry. [ORCID DOI import instructions](https://support.orcid.org/hc/en-us/articles/360022298153-Add-works-using-an-identifier)
3. Check that the version DOI resolves to the PDF and evidence files, that the GitHub tag targets the audited commit, and that the ORCID entry points to the same version. Use the [announcement drafts](ANNOUNCEMENT-DRAFTS.md) only after the links resolve and the project owner approves the wording and posting.
